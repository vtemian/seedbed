use std::cmp::Ordering;
use std::iter::Enumerate;
use std::mem::take;
use std::num::NonZero;
use std::panic::resume_unwind;
use std::path::Path;
use std::slice::Iter;
use std::sync::{Mutex, PoisonError};
use std::thread::{self, ScopedJoinHandle, available_parallelism};
use std::time::Duration;

use seedbed_project::{
    AllowEntry, Allowances, Config, FileFacts, Module, ModuleRoots, ProjectError, ProjectIndex,
    PythonVersion, Role, SourceFile, read_file,
};
use seedbed_python::TextRange;
use seedbed_python_ast::{Ast, LineIndex, Position, SyntaxError, SyntaxFailure};
use seedbed_python_semantic::{Annotations, Semantic};

use crate::diagnostic::{Diagnostic, Diagnostics, PathId};
use crate::rule::{Check, Rule};
use crate::timings::{Stopwatch, Timings};

pub(crate) const DEFERRED_ANNOTATIONS: PythonVersion = PythonVersion {
    major: 3,
    minor: 14,
};

pub struct Place<'run> {
    pub id: PathId,
    pub path: &'run str,
    pub role: Role,
    pub lines: LineIndex<'run>,
}

pub struct FileContext<'run> {
    pub place: Place<'run>,
    pub ast: &'run Ast,
    pub semantic: &'run Semantic,
    pub config: &'run Config,
    pub module: Option<&'run Module>,
}

pub struct RefusedFile<'run> {
    pub place: Place<'run>,
    pub source: &'run [u8],
    pub error: &'run SyntaxError,
}

pub struct ProjectContext<'run> {
    pub root: &'run Path,
    pub files: Vec<FileContext<'run>>,
    pub index: &'run ProjectIndex,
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

    fn place_named(&mut self, rules: &[&'static Rule]) {
        let mut diagnostics = take(&mut self.diagnostics);
        diagnostics.retain_mut(|found| {
            let Some(path) = found.named.take() else {
                return true;
            };
            found.path = self.id_of(&path);
            let Some(file) = self.files.get(found.path.0) else {
                return true;
            };
            !rules
                .iter()
                .any(|rule| rule.name == found.rule && rule.exempt_roles.contains(&file.role))
        });
        self.diagnostics = diagnostics;
    }

    fn filed_under(&self, entry: AllowEntry<'_>) -> String {
        let listed = self.files.iter().map(|file| &file.path);
        let known = listed
            .chain(&self.unlisted)
            .filter(|path| entry.is_about(path))
            .max_by_key(|path| path.len());
        let guessed = || {
            entry
                .key
                .split_once("::")
                .map_or(entry.key, |(path, _)| path)
        };
        known.map_or_else(guessed, String::as_str).to_owned()
    }

    fn sort(&mut self) {
        let mut diagnostics = take(&mut self.diagnostics);
        diagnostics.sort_by(|left, right| self.order(left, right));
        self.diagnostics = diagnostics;
    }

    fn order(&self, left: &Diagnostic, right: &Diagnostic) -> Ordering {
        let key = |found: &Diagnostic| {
            let position = found.position;
            (
                position.line,
                position.column,
                found.range.start,
                found.rule,
            )
        };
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

struct Parsed {
    ast: Ast,
    semantic: Semantic,
    module: Option<Module>,
}

struct Analysed {
    parsed: Result<Parsed, SyntaxFailure>,
    facts: Option<FileFacts>,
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
        let mut analysed = self.analyse_all(&files, workers, scope)?;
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
        let refused = analysed.iter().enumerate();
        let refused: Vec<PathId> = refused
            .filter(|(_, file)| file.parsed.is_err())
            .map(|(at, _)| PathId(at))
            .collect();
        if scope == Scope::Whole && refused.is_empty() {
            let mut watch = Stopwatch::start();
            let facts = analysed.iter_mut().filter_map(|file| file.facts.take());
            let index = ProjectIndex::new(facts.collect());
            timings.index += watch.lap();
            diagnostics.extend(self.check_project(&files, &analysed, &index));
            timings.rules += watch.lap();
        }
        let mut report = Report {
            files,
            diagnostics,
            refused,
            timings,
            unlisted: Vec::new(),
        };
        report.place_named(self.rules);
        self.apply(allowances, scope, &mut report);
        report.sort();
        Ok(report)
    }

    fn apply(&self, mut allowances: Allowances<'_>, scope: Scope, report: &mut Report) {
        let mut diagnostics = take(&mut report.diagnostics);
        diagnostics.retain(|found| {
            let path = report.path(found.path);
            self.refuses(found.rule)
                || !allowances.excuses(found.rule, path, found.subject.as_deref())
        });
        report.diagnostics = diagnostics;
        for entry in allowances.without_reason() {
            if !self.refuses(entry.rule) && looked_at(report, scope, entry) {
                self.fault(report, entry, "has no reason");
            }
        }
        for entry in allowances.unused() {
            if let Some(fault) = self.left_unused(report, scope, entry) {
                self.fault(report, entry, &fault);
            }
        }
    }

    fn left_unused(&self, report: &Report, scope: Scope, entry: AllowEntry<'_>) -> Option<String> {
        if self.refuses(entry.rule) {
            return looked_at(report, scope, entry)
                .then(|| "excuses nothing: a refused file cannot be allowed".to_owned());
        }
        let stale = scope == Scope::Whole && self.could_match(report, entry);
        stale.then(|| {
            named_instead(report, entry)
                .unwrap_or_else(|| "matches no finding; delete it".to_owned())
        })
    }

    fn refuses(&self, name: &str) -> bool {
        self.rules
            .iter()
            .any(|rule| rule.name == name && matches!(rule.check, Check::Refused(_)))
    }

    fn could_match(&self, report: &Report, entry: AllowEntry<'_>) -> bool {
        let refused = report
            .refused
            .iter()
            .any(|id| entry.is_about(report.path(*id)));
        let looked_at = || report.files.iter().any(|file| entry.is_about(&file.path));
        match self.rules.iter().find(|rule| rule.name == entry.rule) {
            Some(rule) => match rule.check {
                Check::Project(_) => report.refused.is_empty(),
                Check::FileAndProject { .. } => {
                    report.refused.is_empty() || !refused && looked_at()
                }
                Check::File(_) | Check::Refused(_) => !refused,
            },
            None => !refused,
        }
    }

    fn fault(&self, report: &mut Report, entry: AllowEntry<'_>, fault: &str) {
        let Some(rule) = self.rules.iter().find(|rule| rule.name == entry.rule) else {
            return;
        };
        let path = report.id_of(&report.filed_under(entry));
        report.diagnostics.push(Diagnostic {
            rule: rule.name,
            path,
            range: TextRange { start: 0, end: 0 },
            position: Position { line: 0, column: 0 },
            message: format!("allow entry `{}` {fault}", entry.key),
            subject: None,
            fault: true,
            named: None,
        });
    }

    fn analyse_all(
        &self,
        files: &[SourceFile],
        workers: usize,
        scope: Scope,
    ) -> Result<Vec<Analysed>, ProjectError> {
        let roots = &ModuleRoots::new(self.root, self.config);
        let queue = Mutex::new(files.iter().enumerate());
        let mut done = thread::scope(|threads| {
            let running: Vec<_> = (0..workers)
                .map(|_| threads.spawn(|| self.work(&queue, roots, scope)))
                .collect();
            running.into_iter().flat_map(finished).collect::<Vec<_>>()
        });
        done.sort_unstable_by_key(|(at, _)| *at);
        done.into_iter().map(|(_, analysed)| analysed).collect()
    }

    fn work(
        &self,
        queue: &Queue<'_>,
        roots: &ModuleRoots,
        scope: Scope,
    ) -> Vec<(usize, Result<Analysed, ProjectError>)> {
        let mut done = Vec::new();
        while let Some((at, file)) = next(queue) {
            done.push((at, self.analyse(at, file, roots, scope)));
        }
        done
    }

    fn analyse(
        &self,
        at: usize,
        file: &SourceFile,
        roots: &ModuleRoots,
        scope: Scope,
    ) -> Result<Analysed, ProjectError> {
        let mut watch = Stopwatch::start();
        let path = self.root.join(&file.path);
        let source = read_file(&path).map_err(|error| ProjectError::Unreadable {
            path,
            reason: error.to_string(),
        })?;
        let read = watch.lap();
        let parsed = Ast::read(source);
        let parse = watch.lap();
        let parsed = parsed.map(|ast| {
            let semantic = Semantic::new(&ast, annotations(self.config));
            let module = roots.module_of(&file.path);
            Parsed {
                ast,
                semantic,
                module,
            }
        });
        let analyse = watch.lap();
        let indexed = parsed.as_ref().ok().filter(|_| scope == Scope::Whole);
        let facts = indexed.map(|parsed| {
            FileFacts::new(file, parsed.module.clone(), &parsed.ast, &parsed.semantic)
        });
        let index = facts.as_ref().map_or(Duration::ZERO, |_| watch.lap());
        let diagnostics = match &parsed {
            Ok(parsed) => self.check_file(&self.context(at, file, parsed)),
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
            analyse,
            index,
            rules: watch.lap(),
        };
        Ok(Analysed {
            parsed,
            facts,
            diagnostics,
            spent,
        })
    }

    fn context<'run>(
        &'run self,
        at: usize,
        file: &'run SourceFile,
        parsed: &'run Parsed,
    ) -> FileContext<'run> {
        FileContext {
            place: Place::new(at, file, parsed.ast.source().as_bytes()),
            ast: &parsed.ast,
            semantic: &parsed.semantic,
            config: self.config,
            module: parsed.module.as_ref(),
        }
    }

    fn check_file(&self, file: &FileContext<'_>) -> Vec<Diagnostic> {
        self.collect(|check, found| {
            if let Check::File(check) | Check::FileAndProject { file: check, .. } = check {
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

    fn check_project(
        &self,
        files: &[SourceFile],
        analysed: &[Analysed],
        index: &ProjectIndex,
    ) -> Vec<Diagnostic> {
        let parsed = files.iter().zip(analysed).enumerate();
        let project = ProjectContext {
            root: self.root,
            files: parsed
                .filter_map(|(at, (file, analysed))| {
                    let parsed = analysed.parsed.as_ref().ok()?;
                    Some(self.context(at, file, parsed))
                })
                .collect(),
            index,
            config: self.config,
        };
        self.collect(|check, found| {
            if let Check::Project(check) | Check::FileAndProject { project: check, .. } = check {
                found.as_project(|found| check(&project, found));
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

fn named_instead(report: &Report, entry: AllowEntry<'_>) -> Option<String> {
    let subject = report
        .diagnostics
        .iter()
        .filter(|found| found.rule == entry.rule && report.path(found.path) == entry.key)
        .filter_map(|found| found.subject.as_deref())
        .min()?;
    Some(format!(
        "matches only findings that have a name; write \"{}::{subject}\"",
        entry.key
    ))
}

fn looked_at(report: &Report, scope: Scope, entry: AllowEntry<'_>) -> bool {
    scope == Scope::Whole || report.files.iter().any(|file| entry.is_about(&file.path))
}

fn annotations(config: &Config) -> Annotations {
    match config.target {
        Some(target) if target >= DEFERRED_ANNOTATIONS => Annotations::Deferred,
        Some(_) | None => Annotations::Evaluated,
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
