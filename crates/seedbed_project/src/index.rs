use std::collections::{BTreeMap, HashMap, HashSet};
use std::mem::take;
use std::time::{Duration, Instant};

use seedbed_python::NodeId;

use crate::facts::{
    CallFact, DefinitionFact, FileFacts, ImportFact, Target, ValueFact, VariableFact,
};
use crate::graph::{ExternalImport, ImportEdge, ImportGraph, ModuleId};
use crate::names::{EndKind, Names, Settled};
use crate::parallel::{both, in_parallel, worker_count};
use crate::role::Role;
use crate::unread::UnreadFact;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FileId(pub(crate) usize);

impl FileId {
    #[must_use]
    pub fn at(self) -> usize {
        self.0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct DefinitionId(usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefinitionKind {
    Function,
    Class,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileExports {
    pub names: Vec<String>,
    pub complete: bool,
}

pub struct ProjectFile {
    pub path: String,
    pub role: Role,
    pub module: ModuleId,
    pub stars: Vec<ModuleId>,
    pub exports: Option<FileExports>,
}

pub struct Decorator {
    pub node: NodeId,
    pub written: Option<String>,
    pub names: Vec<String>,
    pub is_half_read: bool,
}

pub struct Base {
    pub node: NodeId,
    pub names: Vec<String>,
    pub is_half_read: bool,
}

pub struct Definition {
    pub name: String,
    pub kind: DefinitionKind,
    pub file: FileId,
    pub node: NodeId,
    pub statements: usize,
    pub decorators: Vec<Decorator>,
    pub bases: Vec<Base>,
}

pub struct CallSite {
    pub file: FileId,
    pub node: NodeId,
    pub function: Option<DefinitionId>,
    pub in_case: bool,
}

pub struct Variable {
    pub name: String,
    pub file: FileId,
    pub node: NodeId,
}

#[derive(Clone, Copy)]
pub struct ValueSite {
    pub file: FileId,
    pub node: NodeId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnreadKind {
    Attribute,
    Class,
    Function,
    Import,
    Method,
    Property,
    Variable,
}

pub struct Unread {
    pub name: String,
    pub kind: UnreadKind,
    pub file: FileId,
    pub node: NodeId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Resolved {
    Names(Vec<String>),
    Outside,
    Missing,
}

#[derive(Default)]
pub struct ProjectIndex {
    files: Vec<ProjectFile>,
    graph: ImportGraph,
    definitions: Vec<Definition>,
    named: HashMap<String, Vec<DefinitionId>>,
    importers: HashMap<String, Vec<FileId>>,
    names: Names,
    variables: HashMap<String, Vec<Variable>>,
    values: HashMap<String, Vec<ValueSite>>,
    calls: BTreeMap<String, Vec<CallSite>>,
    names_read: HashSet<String>,
    unread: Vec<Unread>,
    half_read: HashSet<String>,
    is_lost: bool,
    saved: Duration,
}

struct Merge {
    names: Names,
    settled: Settled<'static>,
    index: ProjectIndex,
}

struct Uses {
    variables: Vec<VariableFact>,
    unread: Vec<UnreadFact>,
    names: HashSet<String>,
}

struct Reached {
    values: Vec<Vec<String>>,
    calls: Vec<Vec<String>>,
    half_read: HashSet<String>,
    spent: Duration,
}

impl ProjectIndex {
    #[must_use]
    pub fn new(mut files: Vec<FileFacts>) -> Self {
        let read = files.iter_mut().map(|file| Uses {
            variables: take(&mut file.variables),
            unread: take(&mut file.unread),
            names: take(&mut file.names),
        });
        let read = read.collect();
        let (used, linked, saved) = both(|| Self::used(read), || Self::linked(files));
        Self {
            variables: used.variables,
            unread: used.unread,
            names_read: used.names_read,
            saved: linked.saved + saved,
            ..linked
        }
    }

    fn used(files: Vec<Uses>) -> Self {
        let mut index = Self::default();
        for (at, file) in files.into_iter().enumerate() {
            let unread = file.unread.into_iter();
            index.unread.extend(unread.map(|one| Unread {
                name: one.name,
                kind: one.kind,
                file: FileId(at),
                node: one.node,
            }));
            index.add_variables(FileId(at), file.variables);
            index.names_read.extend(file.names);
        }
        let names_read = &index.names_read;
        index.unread.retain(|one| !names_read.contains(&one.name));
        index
    }

    fn linked(mut files: Vec<FileFacts>) -> Self {
        let mut settled = Settled::default();
        let mut merge = Merge {
            names: Names::new(&mut files, &mut settled),
            settled,
            index: Self::default(),
        };
        for file in &files {
            merge.index.graph.add_module(&file.module);
        }
        let mut starts = Vec::with_capacity(files.len());
        for (at, file) in files.iter_mut().enumerate() {
            merge.file(file);
            merge.imports(FileId(at), file);
            starts.push(merge.index.definitions.len());
            merge.definitions(FileId(at), file);
        }
        let started = Instant::now();
        let reached = in_parallel(&files, worker_count(files.len()), |_, file| {
            merge.reached_in(file)
        });
        let spent: Duration = reached.iter().map(|file| file.spent).sum();
        let reached_saved = spent.saturating_sub(started.elapsed());
        let mut values = Vec::with_capacity(files.len());
        let mut calls = Vec::with_capacity(files.len());
        for ((file, reached), start) in files.into_iter().zip(reached).zip(starts) {
            values.push((file.values, reached.values));
            calls.push((file.calls, reached.calls, start));
            merge.index.half_read.extend(reached.half_read);
            merge.index.is_lost |= file.is_lost;
        }
        let (values, calls, saved) = both(|| values_by_name(values), || calls_by_name(calls));
        Self {
            names: merge.names,
            values,
            calls,
            saved: reached_saved + saved,
            ..merge.index
        }
    }

    #[must_use]
    pub fn saved_by_workers(&self) -> Duration {
        self.saved
    }

    pub fn files(&self) -> impl Iterator<Item = (FileId, &ProjectFile)> + '_ {
        (0..).map(FileId).zip(&self.files)
    }

    #[must_use]
    pub fn file(&self, id: FileId) -> &ProjectFile {
        &self.files[id.0]
    }

    #[must_use]
    pub fn graph(&self) -> &ImportGraph {
        &self.graph
    }

    pub fn definitions(&self) -> impl Iterator<Item = (DefinitionId, &Definition)> + '_ {
        (0..).map(DefinitionId).zip(&self.definitions)
    }

    #[must_use]
    pub fn definition(&self, id: DefinitionId) -> &Definition {
        &self.definitions[id.0]
    }

    pub fn definitions_of(&self, name: &str) -> impl Iterator<Item = (DefinitionId, &Definition)> {
        let ids = self.named.get(name).into_iter().flatten();
        ids.map(|id| (*id, self.definition(*id)))
    }

    #[must_use]
    pub fn variables_of(&self, name: &str) -> &[Variable] {
        self.variables.get(name).map_or(&[], Vec::as_slice)
    }

    #[must_use]
    pub fn is_ambiguous(&self, name: &str) -> bool {
        let named = self.named.get(name).map_or(&[][..], Vec::as_slice);
        let definitions = files_of(named, |id| self.definition(*id).file);
        let variables = files_of(self.variables_of(name), |one| one.file);
        let mut stems = definitions.chain(variables).map(|file| {
            let path = self.file(file).path.as_str();
            path.rsplit_once('.').map_or(path, |(stem, _)| stem)
        });
        let first = stems.next();
        stems.any(|stem| Some(stem) != first)
    }

    #[must_use]
    pub fn resolve(&self, name: &str) -> Resolved {
        let mut names = Vec::new();
        for end in self.names.ends(name) {
            let is_found = match end.kind {
                EndKind::Lost => false,
                EndKind::Module => true,
                EndKind::Named if self.names.is_in_project(&end.path) => {
                    self.named.contains_key(&end.path) || self.variables.contains_key(&end.path)
                }
                EndKind::Named if end.path == name => return Resolved::Outside,
                EndKind::Named => true,
            };
            if is_found {
                names.push(end.path);
            }
        }
        if names.is_empty() {
            return Resolved::Missing;
        }
        Resolved::Names(names)
    }

    #[must_use]
    pub fn importers_of(&self, name: &str) -> Vec<FileId> {
        let mut found = self.names.star_importers(name);
        found.extend(self.importers.get(name).into_iter().flatten());
        found.sort_unstable();
        found.dedup();
        found
    }

    #[must_use]
    pub fn is_value(&self, name: &str) -> bool {
        self.values.contains_key(name)
    }

    #[must_use]
    pub fn is_half_read(&self, name: &str) -> bool {
        self.is_lost || self.half_read.contains(name)
    }

    #[must_use]
    pub fn doubtful(&self) -> HashSet<DefinitionId> {
        let definitions = self.definitions();
        let half = definitions.filter(|(_, one)| {
            one.bases.iter().any(|base| base.is_half_read)
                || one.decorators.iter().any(|applied| applied.is_half_read)
        });
        let half: Vec<(DefinitionId, &Definition)> = half.collect();
        let names: Vec<&str> = half.iter().map(|(_, one)| one.name.as_str()).collect();
        let mut found = self.descendants(&names);
        found.extend(half.iter().map(|(id, _)| *id));
        found
    }

    #[must_use]
    pub fn value_sites(&self, name: &str) -> &[ValueSite] {
        self.values.get(name).map_or(&[], Vec::as_slice)
    }

    fn add_variables(&mut self, file: FileId, variables: Vec<VariableFact>) {
        for VariableFact { name, node } in variables {
            let known = self.variables.entry(name.clone()).or_default();
            known.push(Variable { name, file, node });
        }
    }

    #[must_use]
    pub fn calls(&self, name: &str) -> &[CallSite] {
        self.calls.get(name).map_or(&[], Vec::as_slice)
    }

    #[must_use]
    pub fn calls_below(&self, prefix: &str) -> Vec<(&str, &[CallSite])> {
        let prefix = format!("{prefix}.");
        let found = self.calls.range(prefix.clone()..);
        found
            .take_while(|(name, _)| name.starts_with(&prefix))
            .map(|(name, calls)| (name.as_str(), calls.as_slice()))
            .collect()
    }

    #[must_use]
    pub fn kinds(&self, class: &str) -> Vec<&str> {
        self.kinds_from(self.definitions_of(class).map(|(_, one)| one).collect())
    }

    #[must_use]
    pub fn kinds_of(&self, class: DefinitionId) -> Vec<&str> {
        self.kinds_from(vec![self.definition(class)])
    }

    fn kinds_from<'index>(&'index self, classes: Vec<&'index Definition>) -> Vec<&'index str> {
        let mut found: Vec<&str> = Vec::new();
        let mut seen: HashSet<&str> = HashSet::new();
        let mut classes = classes;
        let mut read = 0;
        loop {
            let bases = classes.iter().flat_map(|one| &one.bases);
            let names = bases.flat_map(|base| &base.names).map(String::as_str);
            found.extend(names.filter(|name| seen.insert(name)));
            let Some(next) = found.get(read) else {
                return found;
            };
            classes = self.definitions_of(next).map(|(_, one)| one).collect();
            read += 1;
        }
    }

    #[must_use]
    pub fn is_kind_of(&self, class: &str, kind: &str) -> bool {
        self.kinds(class).contains(&kind)
    }

    #[must_use]
    pub fn is_name_read(&self, name: &str) -> bool {
        self.names_read.contains(name)
    }

    #[must_use]
    pub fn unread(&self) -> &[Unread] {
        &self.unread
    }

    #[must_use]
    pub fn descendants(&self, kinds: &[&str]) -> HashSet<DefinitionId> {
        let mut heirs: HashMap<&str, Vec<DefinitionId>> = HashMap::new();
        for (id, definition) in self.definitions() {
            for name in definition.bases.iter().flat_map(|base| &base.names) {
                heirs.entry(name).or_default().push(id);
            }
        }
        let mut found = HashSet::new();
        let mut waiting: Vec<&str> = kinds.to_vec();
        while let Some(name) = waiting.pop() {
            let mut direct = heirs.remove(name).unwrap_or_default();
            direct.retain(|id| found.insert(*id));
            waiting.extend(direct.iter().map(|id| self.definition(*id).name.as_str()));
        }
        found
    }
}

impl Merge {
    fn file(&mut self, file: &mut FileFacts) {
        let graph = &mut self.index.graph;
        let stars = file.stars.iter().filter_map(|star| graph.module(star));
        let mut stars: Vec<ModuleId> = stars.collect();
        stars.sort_unstable();
        stars.dedup();
        self.index.files.push(ProjectFile {
            path: file.path.clone(),
            role: file.role,
            module: graph.add_module(&file.module),
            stars,
            exports: file.exports.take(),
        });
    }

    fn imports(&mut self, id: FileId, file: &FileFacts) {
        let importer = self.index.files[id.0].module;
        let mut taken: HashSet<String> = HashSet::new();
        for import in &file.imports {
            let name = match &import.member {
                Some(member) => format!("{}.{member}", import.module),
                None => import.module.clone(),
            };
            if let Some(imported) = self.imported(&name, import) {
                self.index.graph.add_import(ImportEdge {
                    importer,
                    imported,
                    file: id,
                    node: import.node,
                    at_module_level: import.at_module_level,
                });
            } else if !self.names.is_folder(&name) {
                self.index.graph.add_external_import(ExternalImport {
                    importer,
                    name: name.clone(),
                    file: id,
                    node: import.node,
                    at_module_level: import.at_module_level,
                });
            }
            if import.member.is_some() {
                taken.extend(self.names.resolve(name, &mut self.settled));
            }
        }
        for name in taken {
            self.index.importers.entry(name).or_default().push(id);
        }
    }

    fn imported(&self, name: &str, import: &ImportFact) -> Option<ModuleId> {
        let graph = &self.index.graph;
        graph.module(name).or_else(|| graph.module(&import.module))
    }

    fn definitions(&mut self, file: FileId, facts: &mut FileFacts) {
        for fact in facts.definitions.drain(..) {
            let DefinitionFact {
                name,
                kind,
                node,
                statements,
                decorators,
                bases,
            } = fact;
            let decorators = decorators.into_iter().map(|decorator| Decorator {
                node: decorator.node,
                written: decorator.written,
                names: self.denoted(&decorator.targets),
                is_half_read: decorator.is_half,
            });
            let decorators = decorators.collect();
            let bases = bases.into_iter().map(|base| Base {
                node: base.node,
                names: {
                    let mut names = self.denoted(&base.targets);
                    names.retain(|name| !name.starts_with('.'));
                    names
                },
                is_half_read: base.is_half,
            });
            let bases = bases.collect();
            let id = DefinitionId(self.index.definitions.len());
            self.index.named.entry(name.clone()).or_default().push(id);
            self.index.definitions.push(Definition {
                name,
                kind,
                file,
                node,
                statements,
                decorators,
                bases,
            });
        }
    }

    fn denoted(&mut self, targets: &[Target]) -> Vec<String> {
        let mut seen: HashSet<String> = HashSet::new();
        let mut found: Vec<String> = Vec::new();
        for target in targets.iter().filter(|target| !target.path.is_empty()) {
            let names = self.names.denoted(target, &mut self.settled).into_iter();
            found.extend(names.filter(|name| seen.insert(name.clone())));
        }
        found
    }

    fn reached_in(&self, file: &FileFacts) -> Reached {
        let started = Instant::now();
        let mut settled = Settled::after(&self.settled);
        let values = file.values_read.iter();
        let values = values.map(|target| self.reached(target, &mut settled));
        let values = values.collect();
        let calls = file.calls.iter().map(|call| {
            let callees = call.callees.iter();
            let names = callees.flat_map(|target| self.reached(target, &mut settled));
            let mut names: Vec<String> = names.collect();
            names.sort_unstable();
            names.dedup();
            names
        });
        let calls = calls.collect();
        let half_read = file.half_read.iter();
        let half_read = half_read.flat_map(|target| self.reached(target, &mut settled));
        let half_read = half_read.collect();
        Reached {
            half_read,
            values,
            calls,
            spent: started.elapsed(),
        }
    }

    fn reached(&self, target: &Target, settled: &mut Settled<'_>) -> Vec<String> {
        if target.path.is_empty() {
            return Vec::new();
        }
        let mut found = self.names.denoted(target, settled);
        let is_loose = |name: &String| {
            !self.index.named.contains_key(name)
                && !self.names.is_module(name)
                && self.names.is_in_project(name)
        };
        if found.iter().any(is_loose)
            && let Some(attribute) = target.attribute_name()
            && !found.contains(&attribute)
        {
            found.push(attribute);
        }
        found
    }
}

fn values_by_name(
    files: Vec<(Vec<ValueFact>, Vec<Vec<String>>)>,
) -> HashMap<String, Vec<ValueSite>> {
    let mut found = HashMap::new();
    for (at, (values, names)) in files.into_iter().enumerate() {
        for value in values {
            let site = ValueSite {
                file: FileId(at),
                node: value.node,
            };
            for name in &names[value.target] {
                add_value(&mut found, name, site);
            }
        }
    }
    found
}

fn add_value(values: &mut HashMap<String, Vec<ValueSite>>, name: &str, site: ValueSite) {
    let Some(sites) = values.get_mut(name) else {
        values.insert(name.to_owned(), vec![site]);
        return;
    };
    let last = sites.last().map(|last| (last.file, last.node.0));
    if last != Some((site.file, site.node.0)) {
        sites.push(site);
    }
}

fn calls_by_name(
    files: Vec<(Vec<CallFact>, Vec<Vec<String>>, usize)>,
) -> BTreeMap<String, Vec<CallSite>> {
    let mut found: BTreeMap<String, Vec<CallSite>> = BTreeMap::new();
    for (at, (calls, names, start)) in files.into_iter().enumerate() {
        for (call, names) in calls.into_iter().zip(names) {
            for name in names {
                found.entry(name).or_default().push(CallSite {
                    file: FileId(at),
                    node: call.node,
                    function: call.function.map(|at| DefinitionId(start + at)),
                    in_case: call.in_case,
                });
            }
        }
    }
    found
}

fn files_of<Item>(items: &[Item], file: impl Fn(&Item) -> FileId) -> impl Iterator<Item = FileId> {
    let mut rest = items;
    std::iter::from_fn(move || {
        let next = file(rest.first()?);
        rest = &rest[rest.partition_point(|item| file(item) <= next)..];
        Some(next)
    })
}
