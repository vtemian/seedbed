use std::collections::{HashMap, HashSet};

use seedbed_python::NodeId;

use crate::facts::{CallFact, DefinitionFact, FileFacts, ImportFact, Target};
use crate::graph::{ExternalImport, ImportEdge, ImportGraph, ModuleId};
use crate::names::{Names, Stars};
use crate::role::Role;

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
}

pub struct Base {
    pub node: NodeId,
    pub names: Vec<String>,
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

#[derive(Default)]
pub struct ProjectIndex {
    files: Vec<ProjectFile>,
    graph: ImportGraph,
    definitions: Vec<Definition>,
    named: HashMap<String, Vec<DefinitionId>>,
    importers: HashMap<String, Vec<FileId>>,
    stars: Stars,
    values: HashSet<String>,
    calls: HashMap<String, Vec<CallSite>>,
    names: HashSet<String>,
}

struct Merge {
    names: Names,
    index: ProjectIndex,
}

impl ProjectIndex {
    #[must_use]
    pub fn new(mut files: Vec<FileFacts>) -> Self {
        let mut merge = Merge {
            names: Names::new(&mut files),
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
        for ((at, file), start) in files.into_iter().enumerate().zip(starts) {
            merge.values(&file.values);
            merge.calls(FileId(at), file.calls, start);
            merge.index.names.extend(file.names);
        }
        ProjectIndex {
            stars: merge.names.into_stars(),
            ..merge.index
        }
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

    pub fn definitions_of(&self, name: &str) -> impl Iterator<Item = &Definition> + '_ {
        let ids = self.named.get(name).into_iter().flatten();
        ids.map(|id| self.definition(*id))
    }

    #[must_use]
    pub fn importers_of(&self, name: &str) -> Vec<FileId> {
        let mut found = self.stars.importers_of(name);
        found.extend(self.importers.get(name).into_iter().flatten());
        found.sort_unstable();
        found.dedup();
        found
    }

    #[must_use]
    pub fn is_value(&self, name: &str) -> bool {
        self.values.contains(name)
    }

    #[must_use]
    pub fn calls(&self, name: &str) -> &[CallSite] {
        self.calls.get(name).map_or(&[], Vec::as_slice)
    }

    #[must_use]
    pub fn kinds(&self, class: &str) -> Vec<&str> {
        let mut found: Vec<&str> = Vec::new();
        let mut seen: HashSet<&str> = HashSet::new();
        let mut next = Some(class);
        let mut read = 0;
        while let Some(class) = next {
            let bases = self.definitions_of(class).flat_map(|one| &one.bases);
            let names = bases.flat_map(|base| &base.names).map(String::as_str);
            found.extend(names.filter(|name| seen.insert(name)));
            next = found.get(read).copied();
            read += 1;
        }
        found
    }

    #[must_use]
    pub fn is_kind_of(&self, class: &str, kind: &str) -> bool {
        self.kinds(class).contains(&kind)
    }

    #[must_use]
    pub fn is_name_read(&self, name: &str) -> bool {
        self.names.contains(name)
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
                taken.extend(self.names.resolve(name));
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
            });
            let decorators = decorators.collect();
            let bases = bases.into_iter().map(|(node, targets)| Base {
                node,
                names: self.denoted(&targets),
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
        let mut found: Vec<String> = Vec::new();
        for target in targets.iter().filter(|target| !target.path.is_empty()) {
            let mut names = self.names.denoted(target);
            names.retain(|name| !found.contains(name));
            found.append(&mut names);
        }
        found
    }

    fn reached(&mut self, target: &Target) -> Vec<String> {
        if target.path.is_empty() {
            return Vec::new();
        }
        let mut found = self.names.denoted(target);
        let is_loose = |name: &String| {
            !self.index.named.contains_key(name)
                && !self.names.is_module(name)
                && self.names.is_in_project(name)
        };
        if target.is_attribute
            && found.iter().any(is_loose)
            && let Some((_, last)) = target.path.rsplit_once('.')
        {
            found.push(format!(".{last}"));
        }
        found
    }

    fn values(&mut self, targets: &HashSet<Target>) {
        for target in targets {
            let names = self.reached(target);
            self.index.values.extend(names);
        }
    }

    fn calls(&mut self, file: FileId, calls: Vec<CallFact>, start: usize) {
        for call in calls {
            let mut names: Vec<String> = Vec::new();
            for target in &call.callees {
                names.extend(self.reached(target));
            }
            names.sort_unstable();
            names.dedup();
            for name in names {
                self.index.calls.entry(name).or_default().push(CallSite {
                    file,
                    node: call.node,
                    function: call.function.map(|at| DefinitionId(start + at)),
                    in_case: call.in_case,
                });
            }
        }
    }
}
