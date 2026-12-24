use std::collections::{HashMap, VecDeque};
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

#[derive(Default)]
struct Node {
    name: String,
    imports: Vec<ImportEdge>,
    importers: Vec<(ModuleId, usize)>,
}

#[derive(Default)]
pub struct ImportGraph {
    nodes: Vec<Node>,
    ids: HashMap<String, ModuleId>,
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
        let mut seen = vec![false; self.nodes.len()];
        let mut came: Vec<Option<&ImportEdge>> = vec![None; self.nodes.len()];
        let mut waiting: VecDeque<ModuleId> = VecDeque::new();
        for module in from {
            if !replace(&mut seen[module.0], true) {
                waiting.push_back(*module);
            }
        }
        while let Some(module) = waiting.pop_front() {
            let edges = self.imports(module).iter().filter(|edge| allowed(edge));
            let mut edges: Vec<&ImportEdge> = edges.collect();
            if let Some(last) = edges.iter().find(|edge| targets[edge.imported.0]) {
                return Some(chain(&came, last));
            }
            edges.retain(|edge| !replace(&mut seen[edge.imported.0], true));
            for edge in edges {
                came[edge.imported.0] = Some(edge);
                waiting.push_back(edge.imported);
            }
        }
        None
    }
}

fn chain<'graph>(
    came: &[Option<&'graph ImportEdge>],
    last: &'graph ImportEdge,
) -> Vec<&'graph ImportEdge> {
    let mut chain = vec![last];
    let mut importer = last.importer;
    while let Some(edge) = came[importer.0] {
        chain.push(edge);
        importer = edge.importer;
    }
    chain.reverse();
    chain
}
