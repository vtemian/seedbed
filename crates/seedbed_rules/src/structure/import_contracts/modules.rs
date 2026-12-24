use std::collections::{BTreeMap, BTreeSet};

use seedbed_project::{ImportGraph, ModuleExpression, ModuleId};

pub(super) struct Modules<'run> {
    pub(super) graph: &'run ImportGraph,
    ids: BTreeMap<&'run str, ModuleId>,
    names: BTreeSet<&'run str>,
}

impl<'run> Modules<'run> {
    pub(super) fn new(graph: &'run ImportGraph) -> Self {
        let ids: BTreeMap<&str, ModuleId> =
            graph.modules().map(|id| (graph.name(id), id)).collect();
        let mut names = BTreeSet::new();
        for name in ids.keys() {
            insert_with_packages(&mut names, name);
        }
        Self { graph, ids, names }
    }

    pub(super) fn all(&self) -> impl Iterator<Item = ModuleId> + '_ {
        self.ids.values().copied()
    }

    pub(super) fn is_in_project(&self, name: &str) -> bool {
        let root = name.split_once('.').map_or(name, |(root, _)| root);
        self.names.contains(root)
    }

    pub(super) fn matching(&self, text: &str) -> Vec<&'run str> {
        let Some(expression) = ModuleExpression::parse(text) else {
            return Vec::new();
        };
        if !expression.is_wildcard() {
            return self.names.get(text).copied().into_iter().collect();
        }
        let names = self.names.iter().copied();
        names.filter(|name| expression.matches(name)).collect()
    }

    pub(super) fn members(&self, name: &str) -> Vec<ModuleId> {
        let below = format!("{name}.");
        let itself = self.ids.get(name).copied().into_iter();
        let inside = self
            .ids
            .range(below.as_str()..)
            .take_while(|(found, _)| found.starts_with(&below));
        itself.chain(inside.map(|(_, id)| *id)).collect()
    }
}

fn insert_with_packages<'run>(names: &mut BTreeSet<&'run str>, name: &'run str) {
    let mut rest = name;
    while names.insert(rest) {
        let Some((package, _)) = rest.rsplit_once('.') else {
            return;
        };
        rest = package;
    }
}

pub(super) fn holds(outer: &str, inner: &str) -> bool {
    inner
        .strip_prefix(outer)
        .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

pub(super) fn overlap(one: &str, other: &str) -> bool {
    holds(one, other) || holds(other, one)
}
