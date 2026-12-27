use std::cmp::Ordering;
use std::collections::HashSet;
use std::mem::take;
use std::path::Path;
use std::time::Duration;

use seedbed_project::{
    AllowEntry, Allowances, Config, Definition, DefinitionId, FileFacts, FileId, Module,
    ModuleRoots, ProjectError, ProjectIndex, PythonVersion, Resolved, Role, SourceFile, Tree,
    drop_in_parallel, in_parallel, read_file, worker_count,
};
use seedbed_python::{Expr, NodeKind, TextRange};
use seedbed_python_ast::{Ast, LineIndex, Position, SyntaxError, SyntaxFailure};
use seedbed_python_semantic::{
    Dialect, Place as NamePlace, QualifiedName, Resolution, Root, Semantic,
};

use crate::diagnostic::{Diagnostic, Diagnostics, PathId};
use crate::ruff::Shared;
use crate::rule::{Check, Rule};
use crate::timings::{Stopwatch, Timings};

const DEFAULT_TARGET: PythonVersion = PythonVersion {
    major: 3,
    minor: 11,
};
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
    pub(crate) shared: Shared,
    pub place: Place<'run>,
    pub ast: &'run Ast,
    pub semantic: &'run Semantic,
    pub config: &'run Config,
    pub module: Option<&'run Module>,
    pub root: &'run Path,
}

pub struct RefusedFile<'run> {
    pub place: Place<'run>,
    pub source: &'run [u8],
    pub error: &'run SyntaxError,
}

pub struct ProjectContext<'run> {
    pub root: &'run Path,
    pub tree: &'run Tree,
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

#[derive(Clone, Copy)]
enum Scope<'run> {
    Whole(&'run Tree),
    Part,
}

impl Scope<'_> {
    fn is_whole(self) -> bool {
        matches!(self, Self::Whole(_))
    }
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

impl FileContext<'_> {
    #[must_use]
    pub fn names_of(&self, place: NamePlace) -> Vec<String> {
        let names = self.semantic.qualified_names(self.ast, place);
        names
            .into_iter()
            .filter_map(|name| self.absolute(name))
            .collect()
    }

    fn absolute(&self, name: QualifiedName) -> Option<String> {
        match name.root {
            Root::Absolute => Some(name.path),
            Root::Local => Some(self.in_module(&name.path)),
            Root::Relative(level) => self.module?.resolve(level, Some(&name.path)),
        }
    }

    fn in_module(&self, path: &str) -> String {
        let module = self.module.map_or(self.place.path, |module| &module.name);
        format!("{module}.{path}")
    }

    fn starred_name(&self, place: NamePlace) -> Option<String> {
        let ast = self.semantic.tree(self.ast, place);
        let mut parts = Vec::new();
        let mut head = place;
        while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(head.node) {
            parts.push(ast.identifier(*attr));
            head.node = *value;
        }
        let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(head.node) else {
            return None;
        };
        let reference = self.semantic.reference(self.semantic.reference_at(head)?);
        if !matches!(
            reference.resolution,
            Resolution::StarImport | Resolution::BuiltinOrStar
        ) {
            return None;
        }
        parts.push(ast.identifier(*id));
        parts.reverse();
        Some(self.in_module(&parts.join(".")))
    }
}

impl<'run> ProjectContext<'run> {
    #[must_use]
    pub fn file(&self, id: FileId) -> &FileContext<'run> {
        &self.files[id.at()]
    }

    #[must_use]
    pub fn definitions_at(
        &self,
        file: &FileContext<'_>,
        place: NamePlace,
    ) -> Vec<(DefinitionId, &'run Definition)> {
        let mut seen = HashSet::new();
        let mut found = Vec::new();
        for name in file
            .names_of(place)
            .into_iter()
            .chain(file.starred_name(place))
        {
            if let Resolved::Names(names) = self.index.resolve(&name) {
                let defined = names
                    .iter()
                    .flat_map(|name| self.index.definitions_of(name));
                found.extend(defined.filter(|(id, _)| seen.insert(*id)));
            }
        }
        found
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
    pub fn run(&self, files: Vec<SourceFile>, tree: &Tree) -> Result<Report, ProjectError> {
        self.report(files, Scope::Whole(tree))
    }

    pub fn run_part(&self, files: Vec<SourceFile>) -> Result<Report, ProjectError> {
        self.report(files, Scope::Part)
    }

    fn report(&self, mut files: Vec<SourceFile>, scope: Scope<'_>) -> Result<Report, ProjectError> {
        let names: Vec<&str> = self.rules.iter().map(|rule| rule.name).collect();
        let allowances = Allowances::new(self.config, &names)?;
        files.sort_unstable_by(|left, right| left.path.cmp(&right.path));
        let workers = worker_count(files.len());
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
        if let Scope::Whole(tree) = scope
            && refused.is_empty()
        {
            let mut watch = Stopwatch::start();
            let facts = analysed.iter_mut().filter_map(|file| file.facts.take());
            let index = ProjectIndex::new(facts.collect());
            timings.index += watch.lap() + index.saved_by_workers();
            let project = self.project(&files, &analysed, &index, tree);
            for (found, spent) in self.check_project(&project, workers) {
                diagnostics.extend(found);
                timings.rules += spent;
            }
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
        drop_in_parallel(analysed, workers);
        Ok(report)
    }

    fn apply(&self, mut allowances: Allowances<'_>, scope: Scope<'_>, report: &mut Report) {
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

    fn left_unused(
        &self,
        report: &Report,
        scope: Scope<'_>,
        entry: AllowEntry<'_>,
    ) -> Option<String> {
        if self.refuses(entry.rule) {
            return looked_at(report, scope, entry)
                .then(|| "excuses nothing: a refused file cannot be allowed".to_owned());
        }
        let stale = scope.is_whole() && self.could_match(report, entry);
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
            marks: Vec::new(),
            subject: None,
            fault: true,
            named: None,
        });
    }

    fn analyse_all(
        &self,
        files: &[SourceFile],
        workers: usize,
        scope: Scope<'_>,
    ) -> Result<Vec<Analysed>, ProjectError> {
        let roots = ModuleRoots::new(self.root, self.config);
        let run = |at, file: &_| self.analyse(at, file, &roots, scope);
        in_parallel(files, workers, run).into_iter().collect()
    }

    fn analyse(
        &self,
        at: usize,
        file: &SourceFile,
        roots: &ModuleRoots,
        scope: Scope<'_>,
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
            let semantic = Semantic::new(&ast, dialect(self.config, &file.path));
            let module = roots.module_of(&file.path);
            Parsed {
                ast,
                semantic,
                module,
            }
        });
        let analyse = watch.lap();
        let indexed = parsed.as_ref().ok().filter(|_| scope.is_whole());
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
            shared: Shared::default(),
            place: Place::new(at, file, parsed.ast.source().as_bytes()),
            ast: &parsed.ast,
            semantic: &parsed.semantic,
            config: self.config,
            module: parsed.module.as_ref(),
            root: self.root,
        }
    }

    fn check_file(&self, file: &FileContext<'_>) -> Vec<Diagnostic> {
        self.collect(|rule, found| {
            if rule.exempt_roles.contains(&file.place.role) {
                return;
            }
            if let Check::File(check) | Check::FileAndProject { file: check, .. } = rule.check {
                check(file, found);
            }
        })
    }

    fn check_refused(&self, file: &RefusedFile<'_>) -> Vec<Diagnostic> {
        self.collect(|rule, found| {
            if let Check::Refused(check) = rule.check {
                check(file, found);
            }
        })
    }

    fn project<'run>(
        &'run self,
        files: &'run [SourceFile],
        analysed: &'run [Analysed],
        index: &'run ProjectIndex,
        tree: &'run Tree,
    ) -> ProjectContext<'run> {
        let parsed = files.iter().zip(analysed).enumerate();
        ProjectContext {
            root: self.root,
            tree,
            files: parsed
                .filter_map(|(at, (file, analysed))| {
                    let parsed = analysed.parsed.as_ref().ok()?;
                    Some(self.context(at, file, parsed))
                })
                .collect(),
            index,
            config: self.config,
        }
    }

    fn check_project(
        &self,
        project: &ProjectContext<'_>,
        workers: usize,
    ) -> Vec<(Vec<Diagnostic>, Duration)> {
        in_parallel(self.rules, workers, |_, rule| {
            let mut watch = Stopwatch::start();
            let found = found_in_project(rule, project);
            (found, watch.lap())
        })
    }

    fn collect<F: Fn(&Rule, &mut Diagnostics)>(&self, run: F) -> Vec<Diagnostic> {
        self.rules
            .iter()
            .flat_map(|rule| Diagnostics::of(rule, |found| run(rule, found)))
            .collect()
    }
}

fn found_in_project(rule: &'static Rule, project: &ProjectContext<'_>) -> Vec<Diagnostic> {
    let (Check::Project(check) | Check::FileAndProject { project: check, .. }) = rule.check else {
        return Vec::new();
    };
    Diagnostics::of(rule, |found| {
        found.as_project(|found| check(project, found));
    })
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

fn looked_at(report: &Report, scope: Scope<'_>, entry: AllowEntry<'_>) -> bool {
    scope.is_whole() || report.files.iter().any(|file| entry.is_about(&file.path))
}

fn dialect(config: &Config, path: &str) -> Dialect {
    let minor = lowest_minor(config);
    if is_stub(path) {
        return Dialect::stub(minor);
    }
    Dialect::module(minor)
}

pub(crate) fn lowest_minor(config: &Config) -> u32 {
    let target = config.target.unwrap_or(DEFAULT_TARGET);
    if target.major > DEFAULT_TARGET.major {
        return u32::MAX;
    }
    target.minor
}

pub(crate) fn is_stub(path: &str) -> bool {
    Path::new(path)
        .extension()
        .is_some_and(|extension| extension == "pyi")
}
