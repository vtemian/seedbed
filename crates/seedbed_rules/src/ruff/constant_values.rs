use std::borrow::Cow;

use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind};
use seedbed_python_ast::{Ast, Constant, Integer};

pub(super) fn text(ast: &Ast, node: NodeId) -> Option<Cow<'_, str>> {
    if !matches!(kind(ast, node), Some(LiteralKind::Str)) {
        return None;
    }
    match ast.constant(node) {
        Some(Constant::Text(text)) => Some(text),
        Some(_) | None => None,
    }
}

pub(super) fn is_filled_text(ast: &Ast, node: NodeId) -> bool {
    text(ast, node).is_some_and(|text| !text.is_empty())
}

pub(super) fn integer(ast: &Ast, node: NodeId) -> Option<Integer> {
    if !matches!(kind(ast, node), Some(LiteralKind::Int)) {
        return None;
    }
    match ast.constant(node) {
        Some(Constant::Integer(value)) => Some(value),
        Some(_) | None => None,
    }
}

pub(super) fn is_true(ast: &Ast, node: NodeId) -> bool {
    matches!(kind(ast, node), Some(LiteralKind::True))
}

fn kind(ast: &Ast, node: NodeId) -> Option<LiteralKind> {
    let NodeKind::Expr(Expr::Constant { value, .. }) = ast.kind(node) else {
        return None;
    };
    Some(value.kind)
}
