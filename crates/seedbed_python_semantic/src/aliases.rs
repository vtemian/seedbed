use std::collections::{HashMap, HashSet};

use crate::Semantic;
use crate::binding::BindingKind;
use crate::import::Import;

pub(crate) struct Aliases {
    members: HashMap<String, HashMap<String, HashSet<String>>>,
}

impl Aliases {
    pub(crate) fn of(model: &Semantic) -> Self {
        let mut members: HashMap<String, HashMap<String, HashSet<String>>> = HashMap::new();
        for (_, binding) in model.bindings() {
            let BindingKind::Import(id) = binding.kind else {
                continue;
            };
            if let Import::Member {
                module: Some(module),
                name,
                ..
            } = model.import(id)
            {
                let local = model.name(binding.name).to_owned();
                let named = members.entry(local).or_default();
                named
                    .entry(name.clone())
                    .or_default()
                    .insert(module.clone());
            }
        }
        Self { members }
    }

    pub(crate) fn holds(&self, local: &str, modules: &[&str], member: &str) -> bool {
        let found = self.members.get(local).and_then(|named| named.get(member));
        found.is_some_and(|found| modules.iter().any(|module| found.contains(*module)))
    }
}
