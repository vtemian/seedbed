use std::collections::HashMap;

use seedbed_python::NodeId;
use seedbed_python_semantic::{BindingId, BindingKind, Semantic};

pub(super) struct ImportBindings(HashMap<u32, BindingId>);

impl ImportBindings {
    pub(super) fn of(semantic: &Semantic) -> Self {
        let found = semantic
            .bindings()
            .filter(|(_, binding)| {
                matches!(binding.kind, BindingKind::Import(_)) && binding.place.quoted.is_none()
            })
            .map(|(id, binding)| (binding.place.node.0, id));
        Self(found.collect())
    }

    pub(super) fn of_alias(&self, alias: NodeId) -> Option<BindingId> {
        self.0.get(&alias.0).copied()
    }
}
