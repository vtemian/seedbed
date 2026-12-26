use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_semantic::{Place, QualifiedName, Target};

use crate::ruff::binding_facts;
use crate::ruff::sites::Site;
use crate::run::FileContext;

pub(super) fn qualified_name(file: &FileContext<'_>, node: NodeId) -> Option<QualifiedName> {
    file.semantic.qualified_name(file.ast, Place::file(node))
}

pub(super) fn name_at(
    file: &FileContext<'_>,
    site: Site<'_>,
    node: NodeId,
) -> Option<QualifiedName> {
    file.semantic.qualified_name(file.ast, site.place(node))
}

pub(super) fn is_builtin(file: &FileContext<'_>, site: Site<'_>, node: NodeId, name: &str) -> bool {
    let NodeKind::Expr(Expr::Name { id, .. }) = site.ast.kind(node) else {
        return false;
    };
    site.ast.identifier(*id) == name && is_unbound(file, site.place(node))
}

pub(super) fn is_unbound(file: &FileContext<'_>, name: Place) -> bool {
    file.semantic
        .reference_at(name)
        .is_some_and(|reference| binding_facts::linear(file).target(reference) == Target::Builtin)
}
