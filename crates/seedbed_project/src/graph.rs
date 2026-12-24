use std::collections::{BTreeMap, HashMap, VecDeque};
use std::mem::replace;

use seedbed_python::NodeId;

use crate::index::FileId;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ModuleId(usize);

pub struct ImportEdge {
    pub importer: ModuleId,
    pub imported: ModuleId,
    pub file: FileId,
    pub node: NodeId,
    pub at_module_level: bool,
}

pub struct ExternalImport {
    pub importer: ModuleId,
    pub name: String,
    pub file: FileId,
    pub node: NodeId,
    pub at_module_level: bool,
}

pub struct ExternalChain<'graph> {
    pub edges: Vec<&'graph ImportEdge>,
    pub last: &'graph ExternalImport,
}

#[derive(Default)]
struct Node {
    name: String,
    imports: Vec<ImportEdge>,
    external: Vec<ExternalImport>,
    importers: Vec<(ModuleId, usize)>,
}

#[derive(Default)]
pub struct ImportGraph {
    nodes: Vec<Node>,
    ids: HashMap<String, ModuleId>,
    external: BTreeMap<String, Vec<(ModuleId, usize)>>,
}

impl ImportGraph {
    pub(crate) fn add_module(&mut self, name: &str) -> ModuleId {
        if let Some(id) = self.ids.get(name) {
            return *id;
        }
        let id = ModuleId(self.nodes.len());
        self.ids.insert(name.to_owned(), id);
        self.nodes.push(Node {
            name: name.to_owned(),
            ..Node::default()
        });
        id
    }

    pub(crate) fn add_import(&mut self, edge: ImportEdge) {
        let ImportEdge {
            importer, imported, ..
        } = edge;
        let imports = &mut self.nodes[importer.0].imports;
        let at = imports.len();
        imports.push(edge);
        self.nodes[imported.0].importers.push((importer, at));
    }

    pub(crate) fn add_external_import(&mut self, import: ExternalImport) {
        let external = &mut self.nodes[import.importer.0].external;
        let place = (import.importer, external.len());
        let importers = self.external.entry(import.name.clone()).or_default();
        importers.push(place);
        external.push(import);
    }

    #[must_use]
    pub fn module(&self, name: &str) -> Option<ModuleId> {
        self.ids.get(name).copied()
    }

    #[must_use]
    pub fn name(&self, id: ModuleId) -> &str {
        &self.nodes[id.0].name
    }

    pub fn modules(&self) -> impl Iterator<Item = ModuleId> + '_ {
        (0..self.nodes.len()).map(ModuleId)
    }

    #[must_use]
    pub fn imports(&self, importer: ModuleId) -> &[ImportEdge] {
        &self.nodes[importer.0].imports
    }

    pub fn importers(&self, imported: ModuleId) -> impl Iterator<Item = &ImportEdge> + '_ {
        let edges = self.nodes[imported.0].importers.iter();
        edges.map(|(importer, at)| &self.nodes[importer.0].imports[*at])
    }

    #[must_use]
    pub fn external_imports(&self, importer: ModuleId) -> &[ExternalImport] {
        &self.nodes[importer.0].external
    }

    pub fn external_importers(&self, name: &str) -> impl Iterator<Item = &ExternalImport> + '_ {
        let inner = format!("{name}.");
        let below = self.external.range(inner.clone()..);
        let below = below.take_while(move |(name, _)| name.starts_with(&inner));
        let itself = self.external.get(name).into_iter();
        let imports = itself.chain(below.map(|(_, imports)| imports)).flatten();
        imports.map(|(importer, at)| &self.nodes[importer.0].external[*at])
    }

    #[must_use]
    pub fn closure(&self, from: ModuleId) -> Vec<ModuleId> {
        let mut reached = vec![false; self.nodes.len()];
        let mut found = Vec::new();
        let mut waiting = vec![from];
        while let Some(module) = waiting.pop() {
            let imported = self.imports(module).iter().map(|edge| edge.imported);
            let new: Vec<ModuleId> = imported
                .filter(|imported| !replace(&mut reached[imported.0], true))
                .collect();
            found.extend(&new);
            waiting.extend(new);
        }
        found
    }

    pub fn shortest_chain<F: Fn(&ImportEdge) -> bool>(
        &self,
        from: &[ModuleId],
        to: &[ModuleId],
        allowed: F,
    ) -> Option<Vec<&ImportEdge>> {
        let mut targets = vec![false; self.nodes.len()];
        for module in to {
            targets[module.0] = true;
        }
        let mut search = Search::new(self, from);
        while let Some(module) = search.waiting.pop_front() {
            let edges = self.imports(module).iter().filter(|edge| allowed(edge));
            let edges: Vec<&ImportEdge> = edges.collect();
            if let Some(last) = edges.iter().find(|edge| targets[edge.imported.0]) {
                let mut chain = search.chain_to(module);
                chain.push(last);
                return Some(chain);
            }
            search.follow(edges);
        }
        None
    }

    pub fn shortest_external_chain<'graph, F: Fn(&ImportEdge) -> bool>(
        &'graph self,
        from: &[ModuleId],
        to: &[&'graph ExternalImport],
        allowed: F,
    ) -> Option<ExternalChain<'graph>> {
        let mut targets: Vec<Option<&ExternalImport>> = vec![None; self.nodes.len()];
        for import in to {
            targets[import.importer.0].get_or_insert(import);
        }
        let mut search = Search::new(self, from);
        while let Some(module) = search.waiting.pop_front() {
            if let Some(last) = targets[module.0] {
                let edges = search.chain_to(module);
                return Some(ExternalChain { edges, last });
            }
            let edges = self.imports(module).iter().filter(|edge| allowed(edge));
            search.follow(edges.collect());
        }
        None
    }
}

struct Search<'graph> {
    seen: Vec<bool>,
    came: Vec<Option<&'graph ImportEdge>>,
    waiting: VecDeque<ModuleId>,
}

impl<'graph> Search<'graph> {
    fn new(graph: &ImportGraph, from: &[ModuleId]) -> Self {
        let mut search = Self {
            seen: vec![false; graph.nodes.len()],
            came: vec![None; graph.nodes.len()],
            waiting: VecDeque::new(),
        };
        for module in from {
            if !replace(&mut search.seen[module.0], true) {
                search.waiting.push_back(*module);
            }
        }
        search
    }

    fn follow(&mut self, edges: Vec<&'graph ImportEdge>) {
        for edge in edges {
            if !replace(&mut self.seen[edge.imported.0], true) {
                self.came[edge.imported.0] = Some(edge);
                self.waiting.push_back(edge.imported);
            }
        }
    }

    fn chain_to(&self, module: ModuleId) -> Vec<&'graph ImportEdge> {
        let mut chain = Vec::new();
        let mut importer = module;
        while let Some(edge) = self.came[importer.0] {
            chain.push(edge);
            importer = edge.importer;
        }
        chain.reverse();
        chain
    }
}
