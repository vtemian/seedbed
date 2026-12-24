use std::collections::HashSet;

use seedbed_project::{ExternalImport, FileId, ImportEdge, ModuleId};
use seedbed_python::NodeId;

use super::ignored::Ignored;
use super::modules::Modules;

pub(super) enum Target<'run> {
    Inside(Vec<ModuleId>),
    Outside(&'run str),
}

pub(super) struct Chain {
    pub(super) file: FileId,
    pub(super) node: NodeId,
    pub(super) path: String,
}

pub(super) struct Search<'run> {
    pub(super) modules: &'run Modules<'run>,
    pub(super) ignored: &'run Ignored,
    pub(super) from: HashSet<ModuleId>,
    pub(super) hidden: HashSet<ModuleId>,
    pub(super) target: Target<'run>,
}

#[derive(Default)]
struct Spent {
    edges: HashSet<(ModuleId, ModuleId)>,
    external: HashSet<ModuleId>,
}

struct Found<'run> {
    heads: Vec<&'run ImportEdge>,
    middle: Vec<ModuleId>,
    tails: Vec<&'run str>,
}

impl<'run> Search<'run> {
    pub(super) fn direct(&self) -> Vec<Chain> {
        let mut found = Vec::new();
        for importer in self.sorted_from() {
            self.direct_from(importer, &mut found);
        }
        found
    }

    fn direct_from(&self, importer: ModuleId, found: &mut Vec<Chain>) {
        let mut seen = HashSet::new();
        let edges = self.modules.graph.imports(importer).iter();
        for edge in edges.filter(|edge| self.reaches(edge)) {
            if !seen.insert(edge.imported) {
                continue;
            }
            let tail = self.modules.graph.name(edge.imported);
            found.push(self.chain((edge.file, edge.node), importer, &[], &[tail]));
        }
        if let Some(import) = self.external_of(importer) {
            let tail = self.external_name();
            found.push(self.chain((import.file, import.node), importer, &[], &[tail]));
        }
    }

    pub(super) fn indirect(&self) -> Vec<Chain> {
        let mut spent = Spent::default();
        let mut found = Vec::new();
        while let Some(route) = self.next_route(&spent) {
            let Some(last) = route.middle.last() else {
                break;
            };
            for head in &route.heads {
                spent.edges.insert((head.importer, head.imported));
                let at = (head.file, head.node);
                found.push(self.chain(at, head.importer, &route.middle, &route.tails));
            }
            match &self.target {
                Target::Inside(targets) => {
                    spent.edges.extend(targets.iter().map(|to| (*last, *to)));
                }
                Target::Outside(_) => {
                    spent.external.insert(*last);
                }
            }
        }
        found
    }

    fn next_route(&self, spent: &Spent) -> Option<Found<'run>> {
        let allowed = |edge: &ImportEdge| {
            !self.ignored.has((edge.importer, edge.imported))
                && !spent.edges.contains(&(edge.importer, edge.imported))
                && !self.hidden.contains(&edge.imported)
                && !self.from.contains(&edge.imported)
        };
        let from = self.sorted_from();
        let graph = self.modules.graph;
        let (edges, tails) = match &self.target {
            Target::Inside(targets) => {
                let through = |edge: &ImportEdge| allowed(edge) && !self.is_direct(edge, targets);
                let mut edges = graph.shortest_chain(&from, targets, through)?;
                let last = edges.pop()?;
                let tails = graph.imports(last.importer).iter();
                let mut tails: Vec<&str> = tails
                    .filter(|edge| targets.contains(&edge.imported) && allowed(edge))
                    .map(|edge| graph.name(edge.imported))
                    .collect();
                tails.sort_unstable();
                tails.dedup();
                (edges, tails)
            }
            Target::Outside(name) => {
                let imports = graph.external_importers(name);
                let imports: Vec<&ExternalImport> = imports
                    .filter(|import| self.is_middle_end(import, spent))
                    .collect();
                let chain = graph.shortest_external_chain(&from, &imports, allowed)?;
                (chain.edges, vec![*name])
            }
        };
        let middle: Vec<ModuleId> = edges.iter().map(|edge| edge.imported).collect();
        let heads = self.heads(*middle.first()?, spent);
        Some(Found {
            heads,
            middle,
            tails,
        })
    }

    fn is_direct(&self, edge: &ImportEdge, targets: &[ModuleId]) -> bool {
        self.from.contains(&edge.importer) && targets.contains(&edge.imported)
    }

    fn is_middle_end(&self, import: &ExternalImport, spent: &Spent) -> bool {
        let importer = import.importer;
        !self.from.contains(&importer)
            && !self.hidden.contains(&importer)
            && !spent.external.contains(&importer)
            && !self.ignored.has_external(importer, &import.name)
    }

    fn heads(&self, first: ModuleId, spent: &Spent) -> Vec<&'run ImportEdge> {
        let edges = self.modules.graph.importers(first);
        let mut heads: Vec<&ImportEdge> = edges
            .filter(|edge| {
                self.from.contains(&edge.importer)
                    && !self.ignored.has((edge.importer, edge.imported))
                    && !spent.edges.contains(&(edge.importer, edge.imported))
            })
            .collect();
        heads.sort_by_key(|edge| self.modules.graph.name(edge.importer));
        heads.dedup_by_key(|edge| edge.importer);
        heads
    }

    fn sorted_from(&self) -> Vec<ModuleId> {
        let mut from: Vec<ModuleId> = self.from.iter().copied().collect();
        from.sort_unstable_by_key(|id| self.modules.graph.name(*id));
        from
    }

    fn reaches(&self, edge: &ImportEdge) -> bool {
        let Target::Inside(targets) = &self.target else {
            return false;
        };
        targets.contains(&edge.imported) && !self.ignored.has((edge.importer, edge.imported))
    }

    fn external_of(&self, importer: ModuleId) -> Option<&'run ExternalImport> {
        let Target::Outside(name) = self.target else {
            return None;
        };
        let imports = self.modules.graph.external_imports(importer).iter();
        imports
            .filter(|import| super::modules::holds(name, &import.name))
            .find(|import| !self.ignored.has_external(importer, &import.name))
    }

    fn external_name(&self) -> &'run str {
        match &self.target {
            Target::Outside(name) => name,
            Target::Inside(_) => "",
        }
    }

    fn chain(
        &self,
        (file, node): (FileId, NodeId),
        head: ModuleId,
        middle: &[ModuleId],
        tails: &[&str],
    ) -> Chain {
        let graph = self.modules.graph;
        let mut path = graph.name(head).to_owned();
        for module in middle {
            path.push_str(" -> ");
            path.push_str(graph.name(*module));
        }
        path.push_str(" -> ");
        path.push_str(&tails.join(" & "));
        Chain { file, node, path }
    }
}
