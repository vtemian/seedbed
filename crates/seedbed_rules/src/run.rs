use std::fs;
use std::iter::Enumerate;
use std::mem::take;
use std::num::NonZero;
use std::panic::resume_unwind;
use std::path::Path;
use std::slice::Iter;
use std::sync::{Mutex, PoisonError};
use std::thread::{self, ScopedJoinHandle, available_parallelism};

use seedbed_project::{Config, ProjectError, Role, SourceFile};
use seedbed_python_ast::{Ast, LineIndex, SyntaxError, SyntaxFailure};

use crate::diagnostic::{Diagnostic, Diagnostics, PathId};
use crate::rule::{Check, Rule};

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
        &self.files[id.0].path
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
}

impl Runner<'_> {
    pub fn run(&self, mut files: Vec<SourceFile>) -> Result<Report, ProjectError> {
        files.sort_unstable_by(|left, right| left.path.cmp(&right.path));
        let mut analysed = self.analyse_all(&files)?;
        let mut diagnostics: Vec<Diagnostic> = analysed
            .iter_mut()
            .flat_map(|file| take(&mut file.diagnostics))
            .collect();
        diagnostics.extend(self.check_project(&files, &analysed));
        diagnostics.sort_by(|left, right| order(left).cmp(&order(right)));
        Ok(Report { files, diagnostics })
    }

    fn analyse_all(&self, files: &[SourceFile]) -> Result<Vec<Analysed>, ProjectError> {
        let queue = Mutex::new(files.iter().enumerate());
        let workers = available_parallelism()
            .map_or(1, NonZero::get)
            .min(files.len());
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
        let path = self.root.join(&file.path);
        let source = fs::read(&path).map_err(|error| ProjectError::Unreadable {
            path,
            reason: error.to_string(),
        })?;
        let parsed = Ast::read(source);
        let diagnostics = match &parsed {
            Ok(ast) => self.check_file(&self.context(at, file, ast)),
            Err(failure) => self.check_refused(&RefusedFile {
                place: Place::new(at, file, &failure.source),
                source: &failure.source,
                error: &failure.error,
            }),
        };
        Ok(Analysed {
            parsed,
            diagnostics,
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

fn next<'run>(queue: &Queue<'run>) -> Option<(usize, &'run SourceFile)> {
    queue.lock().unwrap_or_else(PoisonError::into_inner).next()
}

fn finished<T>(worker: ScopedJoinHandle<'_, T>) -> T {
    worker.join().unwrap_or_else(|panic| resume_unwind(panic))
}

fn order(found: &Diagnostic) -> (PathId, usize, &str, &str) {
    (found.path, found.range.start, found.rule, &found.message)
}
