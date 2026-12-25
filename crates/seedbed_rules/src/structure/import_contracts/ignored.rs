use std::collections::HashSet;

use seedbed_project::{IgnoredImport, ModuleExpression, ModuleId};

use super::modules::Modules;

#[derive(Default)]
pub(super) struct Ignored {
    internal: HashSet<(ModuleId, ModuleId)>,
    external: HashSet<(ModuleId, String)>,
}

impl Ignored {
    pub(super) fn new<'listed>(
        modules: &Modules<'_>,
        listed: &'listed [String],
    ) -> (Self, Vec<&'listed str>) {
        let mut ignored = Self::default();
        let mut unmatched = Vec::new();
        for text in listed {
            let found = IgnoredImport::parse(text).map_or(0, |one| ignored.add(modules, &one));
            if found == 0 {
                unmatched.push(text.as_str());
            }
        }
        (ignored, unmatched)
    }

    fn add(&mut self, modules: &Modules<'_>, expression: &IgnoredImport) -> usize {
        let graph = modules.graph;
        modules
            .all()
            .filter(|importer| expression.importer.matches(graph.name(*importer)))
            .map(|importer| self.add_from(modules, importer, &expression.imported))
            .sum()
    }

    fn add_from(
        &mut self,
        modules: &Modules<'_>,
        importer: ModuleId,
        wanted: &ModuleExpression,
    ) -> usize {
        let graph = modules.graph;
        let mut found = 0;
        for edge in graph.imports(importer) {
            if wanted.matches(graph.name(edge.imported)) {
                self.internal.insert((importer, edge.imported));
                found += 1;
            }
        }
        let external = graph.external_imports(importer).iter();
        let roots = external.map(|import| root_of(&import.name));
        for root in roots.filter(|root| wanted.matches(root)) {
            self.external.insert((importer, root.to_owned()));
            found += 1;
        }
        found
    }

    pub(super) fn has(&self, edge: (ModuleId, ModuleId)) -> bool {
        self.internal.contains(&edge)
    }

    pub(super) fn has_external(&self, importer: ModuleId, name: &str) -> bool {
        self.external
            .contains(&(importer, root_of(name).to_owned()))
    }
}

fn root_of(name: &str) -> &str {
    name.split_once('.').map_or(name, |(root, _)| root)
}
