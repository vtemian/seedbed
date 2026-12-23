use std::cmp::Ordering;
use std::fs;
use std::iter::Enumerate;
use std::mem::take;
use std::num::NonZero;
use std::panic::resume_unwind;
use std::path::Path;
use std::slice::Iter;
use std::sync::{Mutex, PoisonError};
use std::thread::{self, ScopedJoinHandle, available_parallelism};

use seedbed_project::{AllowEntry, Allowances, Config, ProjectError, Role, SourceFile};
use seedbed_python::TextRange;
use seedbed_python_ast::{Ast, LineIndex, Position, SyntaxError, SyntaxFailure};

use crate::diagnostic::{Diagnostic, Diagnostics, PathId};
use crate::rule::{Check, Rule};
use crate::timings::{Stopwatch, Timings};

pub struct Place<'run> {
    pub id: PathId,
    pub path: &'run str,
    pub role: Role,
    pub lines: LineIndex<'run>,
}

pub struct FileContext<'run> {
    pub place: Place<'run>,
    pub ast: &'run Ast,
    pub config: &'run Config,
}

pub struct RefusedFile<'run> {
    pub place: Place<'run>,
    pub source: &'run [u8],
    pub error: &'run SyntaxError,
}

pub struct ProjectContext<'run> {
    pub files: Vec<FileContext<'run>>,
    pub config: &'run Config,
}

pub struct Report {
    pub files: Vec<SourceFile>,
    pub diagnostics: Vec<Diagnostic>,
    pub refused: Vec<PathId>,
    pub timings: Timings,
    unlisted: Vec<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    Whole,
    Part,
}

impl<'run> Place<'run> {
    fn new(at: usize, file: &'run SourceFile, source: &'run [u8]) -> Self {
        Self {
            id: PathId(at),
            path: &file.path,
            role: file.role,
            lines: LineIndex::new(source),
        }
    }
}

impl Report {
    #[must_use]
    pub fn path(&self, id: PathId) -> &str {
        match self.files.get(id.0) {
            Some(file) => &file.path,
            None => &self.unlisted[id.0 - self.files.len()],
        }
    }

    fn id_of(&mut self, path: &str) -> PathId {
        let found = self
            .files
            .binary_search_by(|file| file.path.as_str().cmp(path));
        if let Ok(at) = found {
            return PathId(at);
        }
        let at = self
            .unlisted
            .iter()
            .position(|unlisted| unlisted == path)
            .unwrap_or_else(|| {
                self.unlisted.push(path.to_owned());
                self.unlisted.len() - 1
            });
        PathId(self.files.len() + at)
    }

    fn was_refused(&self, path: &str) -> bool {
        self.refused.iter().any(|id| self.path(*id) == path)
    }

    fn sort(&mut self) {
        let mut diagnostics = take(&mut self.diagnostics);
        diagnostics.sort_by(|left, right| self.order(left, right));
        self.diagnostics = diagnostics;
    }

    fn order(&self, left: &Diagnostic, right: &Diagnostic) -> Ordering {
        let key = |found: &Diagnostic| (found.position.line, found.range.start, found.rule);
        self.path(left.path)
            .cmp(self.path(right.path))
            .then_with(|| key(left).cmp(&key(right)))
            .then_with(|| left.message.cmp(&right.message))
    }
}

pub struct Runner<'run> {
    pub root: &'run Path,
    pub config: &'run Config,
    pub rules: &'run [&'static Rule],
}

type Queue<'run> = Mutex<Enumerate<Iter<'run, SourceFile>>>;

struct Analysed {
    parsed: Result<Ast, SyntaxFailure>,
    diagnostics: Vec<Diagnostic>,
    spent: Timings,
}

impl Runner<'_> {
    pub fn run(&self, files: Vec<SourceFile>) -> Result<Report, ProjectError> {
        self.report(files, Scope::Whole)
    }

    pub fn run_part(&self, files: Vec<SourceFile>) -> Result<Report, ProjectError> {
        self.report(files, Scope::Part)
    }

    fn report(&self, mut files: Vec<SourceFile>, scope: Scope) -> Result<Report, ProjectError> {
        let names: Vec<&str> = self.rules.iter().map(|rule| rule.name).collect();
        let allowances = Allowances::new(self.config, &names)?;
        files.sort_unstable_by(|left, right| left.path.cmp(&right.path));
        let workers = workers(files.len());
        let mut analysed = self.analyse_all(&files, workers)?;
        let mut timings = Timings {
            workers,
            ..Timings::default()
        };
        for file in &analysed {
            timings.add(&file.spent);
        }
        let mut diagnostics: Vec<Diagnostic> = analysed
            .iter_mut()
            .flat_map(|file| take(&mut file.diagnostics))
            .collect();
        if scope == Scope::Whole {
            let mut watch = Stopwatch::start();
            diagnostics.extend(self.check_project(&files, &analysed));
            timings.rules += watch.lap();
        }
        let refused = analysed.iter().enumerate();
        let refused = refused
            .filter(|(_, file)| file.parsed.is_err())
            .map(|(at, _)| PathId(at))
            .collect();
        let mut report = Report {
            files,
            diagnostics,
            refused,
            timings,
            unlisted: Vec::new(),
        };
        self.apply(allowances, scope, &mut report);
        report.sort();
        Ok(report)
    }

    fn apply(&self, mut allowances: Allowances<'_>, scope: Scope, report: &mut Report) {
        let mut diagnostics = take(&mut report.diagnostics);
        diagnostics.retain(|found| {
            found.subject.as_deref().is_none_or(|subject| {
                !allowances.excuses(found.rule, report.path(found.path), subject)
            })
        });
        report.diagnostics = diagnostics;
        for entry in allowances.without_reason() {
            if scope == Scope::Whole || report.files.iter().any(|file| file.path == entry.path) {
                self.fault(report, entry, "has no reason");
            }
        }
        if scope == Scope::Part {
            return;
        }
        for entry in allowances.unused() {
            if self.could_match(report, entry) {
                self.fault(report, entry, "matches no finding; delete it");
            }
        }
    }

    fn could_match(&self, report: &Report, entry: AllowEntry<'_>) -> bool {
        let needs_every_file = self
            .rules
            .iter()
            .any(|rule| rule.name == entry.rule && matches!(rule.check, Check::Project(_)));
        if needs_every_file {
            return report.refused.is_empty();
        }
        !report.was_refused(entry.path)
    }

    fn fault(&self, report: &mut Report, entry: AllowEntry<'_>, fault: &str) {
        let Some(rule) = self.rules.iter().find(|rule| rule.name == entry.rule) else {
            return;
        };
        let path = report.id_of(entry.path);
        report.diagnostics.push(Diagnostic {
            rule: rule.name,
            path,
            range: TextRange { start: 0, end: 0 },
            position: Position { line: 0, column: 0 },
            message: format!("allow entry `{}` {fault}", entry.key),
            subject: None,
        });
    }

    fn analyse_all(
        &self,
        files: &[SourceFile],
        workers: usize,
    ) -> Result<Vec<Analysed>, ProjectError> {
        let queue = Mutex::new(files.iter().enumerate());
        let mut done = thread::scope(|scope| {
            let running: Vec<_> = (0..workers)
                .map(|_| scope.spawn(|| self.work(&queue)))
                .collect();
            running.into_iter().flat_map(finished).collect::<Vec<_>>()
        });
        done.sort_unstable_by_key(|(at, _)| *at);
        done.into_iter().map(|(_, analysed)| analysed).collect()
    }

    fn work(&self, queue: &Queue<'_>) -> Vec<(usize, Result<Analysed, ProjectError>)> {
        let mut done = Vec::new();
        while let Some((at, file)) = next(queue) {
            done.push((at, self.analyse(at, file)));
        }
        done
    }

    fn analyse(&self, at: usize, file: &SourceFile) -> Result<Analysed, ProjectError> {
        let mut watch = Stopwatch::start();
        let path = self.root.join(&file.path);
        let source = fs::read(&path).map_err(|error| ProjectError::Unreadable {
            path,
            reason: error.to_string(),
        })?;
        let read = watch.lap();
        let parsed = Ast::read(source);
        let parse = watch.lap();
        let diagnostics = match &parsed {
            Ok(ast) => self.check_file(&self.context(at, file, ast)),
            Err(failure) => self.check_refused(&RefusedFile {
                place: Place::new(at, file, &failure.source),
                source: &failure.source,
                error: &failure.error,
            }),
        };
        let spent = Timings {
            workers: 1,
            read,
            parse,
            rules: watch.lap(),
        };
        Ok(Analysed {
            parsed,
            diagnostics,
            spent,
        })
    }

    fn context<'run>(
        &'run self,
        at: usize,
        file: &'run SourceFile,
        ast: &'run Ast,
    ) -> FileContext<'run> {
        FileContext {
            place: Place::new(at, file, ast.source().as_bytes()),
            ast,
            config: self.config,
        }
    }

    fn check_file(&self, file: &FileContext<'_>) -> Vec<Diagnostic> {
        self.collect(|check, found| {
            if let Check::File(check) = check {
                check(file, found);
            }
        })
    }

    fn check_refused(&self, file: &RefusedFile<'_>) -> Vec<Diagnostic> {
        self.collect(|check, found| {
            if let Check::Refused(check) = check {
                check(file, found);
            }
        })
    }

    fn check_project(&self, files: &[SourceFile], analysed: &[Analysed]) -> Vec<Diagnostic> {
        let parsed = files.iter().zip(analysed).enumerate();
        let project = ProjectContext {
            files: parsed
                .filter_map(|(at, (file, analysed))| {
                    let ast = analysed.parsed.as_ref().ok()?;
                    Some(self.context(at, file, ast))
                })
                .collect(),
            config: self.config,
        };
        self.collect(|check, found| {
            if let Check::Project(check) = check {
                check(&project, found);
            }
        })
    }

    fn collect<F: Fn(Check, &mut Diagnostics)>(&self, run: F) -> Vec<Diagnostic> {
        self.rules
            .iter()
            .flat_map(|rule| Diagnostics::of(rule, |found| run(rule.check, found)))
            .collect()
    }
}

fn workers(files: usize) -> usize {
    available_parallelism().map_or(1, NonZero::get).min(files)
}

fn next<'run>(queue: &Queue<'run>) -> Option<(usize, &'run SourceFile)> {
    queue.lock().unwrap_or_else(PoisonError::into_inner).next()
}

fn finished<T>(worker: ScopedJoinHandle<'_, T>) -> T {
    worker.join().unwrap_or_else(|panic| resume_unwind(panic))
}
