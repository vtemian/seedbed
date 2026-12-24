use std::collections::HashSet;

use seedbed_project::{Contract, ContractKind, Layer, LayerModule, ModuleId};
use seedbed_python_ast::Position;

use crate::diagnostic::ProjectDiagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::ProjectContext;

mod chains;
mod ignored;
mod modules;

use chains::{Chain, Search, Target};
use ignored::Ignored;
use modules::{Modules, overlap};

pub(crate) const IMPORT_CONTRACTS: Rule = Rule {
    name: "import-contracts",
    summary: "an import that breaks a contract of [tool.seedbed.imports]",
    advice: "move the code to a module that may import it, or pass the value in",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::Project(check),
};

struct Checking<'run, 'found> {
    project: &'run ProjectContext<'run>,
    modules: &'run Modules<'run>,
    name: &'run str,
    found: &'found mut ProjectDiagnostics,
    faults: HashSet<String>,
    reported: HashSet<(usize, u32, String)>,
}

#[derive(Clone, Copy)]
struct Pair<'run> {
    from: &'run str,
    to: &'run str,
}

fn check(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    if project.config.contracts.is_empty() {
        return;
    }
    let modules = Modules::new(project.index.graph());
    for contract in &project.config.contracts {
        let mut checking = Checking {
            project,
            modules: &modules,
            name: &contract.name,
            found: &mut *found,
            faults: HashSet::new(),
            reported: HashSet::new(),
        };
        checking.contract(contract);
    }
}

impl<'run> Checking<'run, '_> {
    fn contract(&mut self, contract: &'run Contract) {
        let (ignored, unmatched) = Ignored::new(self.modules, &contract.ignore_imports);
        for text in unmatched {
            self.fault(&format!("ignored import `{text}` matches no import"));
        }
        match &contract.kind {
            ContractKind::Layers { layers, containers } => {
                self.layers(layers, containers, &ignored);
            }
            ContractKind::Independence { modules } => self.independence(modules, &ignored),
            ContractKind::Forbidden {
                source_modules,
                forbidden_modules,
                allow_indirect_imports,
            } => {
                let sources = self.resolve("source_modules", source_modules);
                let forbidden = self.forbidden(forbidden_modules);
                for from in &sources {
                    self.forbid_from(from, &forbidden, &ignored, *allow_indirect_imports);
                }
            }
        }
    }

    fn forbid_from(
        &mut self,
        from: &'run str,
        forbidden: &[&'run str],
        ignored: &Ignored,
        allow_indirect: bool,
    ) {
        for to in forbidden {
            self.forbid(Pair { from, to }, ignored, allow_indirect);
        }
    }

    fn unmatched(&mut self, listed: &str) {
        self.fault(&format!("`{listed}` matches no module"));
    }

    fn resolve(&mut self, key: &str, listed: &'run [String]) -> Vec<&'run str> {
        if listed.is_empty() {
            self.unmatched(key);
        }
        let mut resolved = Vec::new();
        let mut empty = Vec::new();
        for text in listed {
            let matched = self.modules.matching(text);
            if matched.is_empty() {
                empty.push(text);
            }
            resolved.extend(matched);
        }
        let is_nothing = resolved.is_empty();
        for text in empty {
            if is_nothing || !text.contains('*') {
                self.unmatched(text);
            }
        }
        resolved.sort_unstable();
        resolved.dedup();
        resolved
    }

    fn forbidden(&mut self, listed: &'run [String]) -> Vec<&'run str> {
        if listed.is_empty() {
            self.unmatched("forbidden_modules");
        }
        let mut resolved = Vec::new();
        for text in listed {
            if !text.contains('*') && !self.modules.is_in_project(text) {
                resolved.push(text.as_str());
                continue;
            }
            let matched = self.modules.matching(text);
            if matched.is_empty() {
                self.unmatched(text);
            }
            resolved.extend(matched);
        }
        resolved.sort_unstable();
        resolved.dedup();
        resolved
    }

    fn forbid(&mut self, pair: Pair<'run>, ignored: &Ignored, allow_indirect: bool) {
        if overlap(pair.from, pair.to) {
            return;
        }
        let target = if self.modules.is_in_project(pair.to) {
            Target::Inside(self.modules.members(pair.to))
        } else {
            Target::Outside(pair.to)
        };
        let search = Search {
            modules: self.modules,
            ignored,
            from: self.modules.members(pair.from).into_iter().collect(),
            hidden: HashSet::new(),
            target,
        };
        self.report(&search, &pair, !allow_indirect);
    }

    fn independence(&mut self, listed: &'run [String], ignored: &Ignored) {
        let names = self.resolve("modules", listed);
        if self.overlapping(&names) {
            return;
        }
        for from in &names {
            for to in names.iter().filter(|to| *to != from) {
                self.separate(Pair { from, to }, &names, ignored);
            }
        }
    }

    fn overlapping(&mut self, names: &[&str]) -> bool {
        let mut sorted = names.to_vec();
        sorted.sort_unstable();
        let mut found = false;
        for (at, outer) in sorted.iter().enumerate() {
            let inner = sorted.iter().skip(at + 1);
            for inner in inner.filter(|inner| overlap(outer, inner)) {
                self.fault(&format!("`{outer}` and `{inner}` overlap"));
                found = true;
            }
        }
        found
    }

    fn separate(&mut self, pair: Pair<'_>, others: &[&str], ignored: &Ignored) {
        let hidden = others
            .iter()
            .filter(|name| **name != pair.from && **name != pair.to)
            .flat_map(|name| self.modules.members(name))
            .collect::<HashSet<ModuleId>>();
        let search = Search {
            modules: self.modules,
            ignored,
            from: self.modules.members(pair.from).into_iter().collect(),
            hidden,
            target: Target::Inside(self.modules.members(pair.to)),
        };
        self.report(&search, &pair, true);
    }

    fn layers(&mut self, layers: &[String], containers: &'run [String], ignored: &Ignored) {
        let layers: Vec<Layer> = layers
            .iter()
            .filter_map(|text| Layer::parse(text))
            .collect();
        let parents: Vec<Option<&str>> = if containers.is_empty() {
            vec![None]
        } else {
            let resolved = self.resolve("containers", containers);
            resolved.into_iter().map(Some).collect()
        };
        let mut is_present = parents.is_empty();
        for container in parents {
            is_present |= self.stack(container, &layers, ignored);
        }
        let mut modules = layers.iter().flat_map(|layer| &layer.modules);
        if !is_present && modules.all(|module| module.optional) {
            self.unmatched("layers");
        }
    }

    fn stack(&mut self, container: Option<&str>, layers: &[Layer], ignored: &Ignored) -> bool {
        let mut present = Vec::with_capacity(layers.len());
        for layer in layers {
            let mut names = Vec::new();
            for module in &layer.modules {
                names.extend(self.layer_module(container, module));
            }
            present.push(names);
        }
        let all: Vec<&str> = present.iter().flatten().map(String::as_str).collect();
        if self.overlapping(&all) {
            return true;
        }
        for (at, higher) in present.iter().enumerate() {
            let lower = present.iter().skip(at + 1).flatten();
            for from in lower {
                self.below(from, higher, &all, ignored);
            }
            if layers[at].independent {
                self.siblings(higher, &all, ignored);
            }
        }
        !all.is_empty()
    }

    fn layer_module(&mut self, container: Option<&str>, module: &LayerModule) -> Option<String> {
        let name = match container {
            Some(container) => format!("{container}.{}", module.name),
            None => module.name.clone(),
        };
        if !self.modules.matching(&name).is_empty() {
            return Some(name);
        }
        if !module.optional {
            self.unmatched(&name);
        }
        None
    }

    fn below(&mut self, from: &str, higher: &[String], all: &[&str], ignored: &Ignored) {
        for to in higher {
            self.separate(Pair { from, to }, all, ignored);
        }
    }

    fn siblings(&mut self, names: &[String], all: &[&str], ignored: &Ignored) {
        for from in names {
            let others: Vec<String> = names.iter().filter(|to| *to != from).cloned().collect();
            self.below(from, &others, all, ignored);
        }
    }

    fn report(&mut self, search: &Search<'_>, pair: &Pair<'_>, indirect: bool) {
        let mut chains = search.direct();
        if indirect {
            chains.extend(search.indirect());
        }
        for chain in chains {
            self.chain(pair, &chain);
        }
    }

    fn chain(&mut self, pair: &Pair<'_>, chain: &Chain) {
        let message = format!(
            "{}: {} must not import {}: {}",
            self.name, pair.from, pair.to, chain.path
        );
        let key = (chain.file.at(), chain.node.0, message.clone());
        if !self.reported.insert(key) {
            return;
        }
        let Some(file) = self.project.files.get(chain.file.at()) else {
            return;
        };
        match file.ast.enclosing_dotted_name(chain.node) {
            Some(subject) => self.found.push_named(file, chain.node, &subject, message),
            None => self.found.push(file, chain.node, message),
        }
    }

    fn fault(&mut self, fault: &str) {
        let message = format!("{}: {fault}", self.name);
        if self.faults.insert(message.clone()) {
            let position = Position { line: 0, column: 0 };
            self.found.push_path("pyproject.toml", position, message);
        }
    }
}
