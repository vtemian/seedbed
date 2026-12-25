use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind};
use seedbed_python_ast::Ast;

pub(super) fn is_none(ast: &Ast, node: NodeId) -> bool {
    matches!(literal_kind(ast, node), Some(LiteralKind::None))
}

pub(super) fn is_constant_non_singleton(ast: &Ast, node: NodeId) -> bool {
    is_constant(ast, node) && !is_singleton(ast, node)
}

fn is_singleton(ast: &Ast, node: NodeId) -> bool {
    matches!(
        literal_kind(ast, node),
        Some(LiteralKind::None | LiteralKind::True | LiteralKind::False | LiteralKind::Ellipsis)
    )
}

fn is_constant(ast: &Ast, node: NodeId) -> bool {
    let mut waiting = vec![node];
    while let Some(node) = waiting.pop() {
        if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(node) {
            waiting.extend_from_slice(ast.list(*elts));
        } else if literal_kind(ast, node).is_none() {
            return false;
        }
    }
    true
}

fn literal_kind(ast: &Ast, node: NodeId) -> Option<LiteralKind> {
    let NodeKind::Expr(Expr::Constant { value, .. }) = ast.kind(node) else {
        return None;
    };
    Some(value.kind)
}
