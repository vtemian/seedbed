use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_semantic::{Place, QualifiedName};

use crate::ruff::star_builtins;
use crate::run::FileContext;

pub(super) fn resolved(file: &FileContext<'_>, place: Place) -> Option<QualifiedName> {
    let tree = file.semantic.tree(file.ast, place);
    if place.quoted.is_none()
        && let Some(name) = star_builtins::qualified_name(file, place.node)
    {
        return Some(name);
    }
    if !matches!(
        tree.kind(place.node),
        NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
    ) {
        return None;
    }
    file.semantic.qualified_names(file.ast, place).pop()
}

pub(super) fn of_node(file: &FileContext<'_>, node: NodeId) -> Option<QualifiedName> {
    resolved(file, Place::file(node))
}
