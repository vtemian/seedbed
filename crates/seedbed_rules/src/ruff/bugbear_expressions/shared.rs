use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, Constant};
use seedbed_python_semantic::Place;

use crate::ruff::seen_name;
use crate::ruff::sites::Site;
use crate::run::FileContext;

pub(super) fn descendants(ast: &Ast, roots: &[NodeId]) -> impl Iterator<Item = NodeId> {
    let mut waiting: Vec<NodeId> = roots.iter().rev().copied().collect();
    std::iter::from_fn(move || {
        let node = waiting.pop()?;
        let from = waiting.len();
        waiting.extend(ast.children(node));
        waiting[from..].reverse();
        Some(node)
    })
}

pub(super) fn is_named(file: &FileContext<'_>, node: NodeId, path: &str) -> bool {
    seen_name::qualified_name(file, Place::file(node)).is_some_and(|name| name.is(path))
}

pub(super) fn is_named_at(
    file: &FileContext<'_>,
    site: Site<'_>,
    node: NodeId,
    path: &str,
) -> bool {
    seen_name::qualified_name(file, site.place(node)).is_some_and(|name| name.is(path))
}

pub(super) fn text(ast: &Ast, node: NodeId) -> Option<std::borrow::Cow<'_, str>> {
    match ast.constant(node) {
        Some(Constant::Text(text)) => Some(text),
        Some(
            Constant::Bytes(_)
            | Constant::Integer(_)
            | Constant::Float(_)
            | Constant::Imaginary(_)
            | Constant::Bool(_)
            | Constant::None
            | Constant::Ellipsis,
        )
        | None => None,
    }
}

pub(super) fn call_parts(ast: &Ast, call: NodeId) -> Option<(NodeId, &[NodeId], &[NodeId])> {
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(call)
    else {
        return None;
    };
    Some((*func, ast.list(*args), ast.list(*keywords)))
}

pub(super) fn dotted(ast: &Ast, node: NodeId) -> Option<String> {
    let mut parts = Vec::new();
    let mut node = node;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(node) {
        parts.push(ast.identifier(*attr));
        node = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) else {
        return None;
    };
    parts.push(ast.identifier(*id));
    parts.reverse();
    Some(parts.join("."))
}
