use seedbed_python_semantic::{BindingId, Place, ScopeKind, Target, is_builtin};

use crate::ruff::binding_facts;
use crate::run::FileContext;

pub(super) struct Reached {
    pub(super) id: BindingId,
    pub(super) is_first: bool,
}

pub(super) fn resolve(file: &FileContext<'_>, place: Place) -> Option<Reached> {
    let reference = file.semantic.reference_at(place)?;
    let linear = binding_facts::linear(file);
    let Target::Binding(id) = linear.target(reference) else {
        return None;
    };
    Some(Reached {
        id,
        is_first: linear.is_first(id) && !linear.is_declared_elsewhere(file.semantic.binding(id)),
    })
}

pub(super) fn only(file: &FileContext<'_>, place: Place) -> Option<BindingId> {
    let found = resolve(file, place)?;
    let binding = file.semantic.binding(found.id);
    let scope = file.semantic.scope(binding.scope);
    let shadows_builtin =
        scope.kind == ScopeKind::Module && is_builtin(file.semantic.name(binding.name));
    (found.is_first && !shadows_builtin).then_some(found.id)
}
