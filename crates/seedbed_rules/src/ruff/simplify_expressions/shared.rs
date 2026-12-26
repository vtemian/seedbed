use seedbed_python::{CmpOperator, Expr, LiteralKind, NodeId, NodeKind, UnaryOperator};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Place;

use crate::ruff::star_builtins;
use crate::ruff::trees::{self, Tree};
use crate::run::FileContext;

pub(super) fn of_kind<'file>(
    file: &FileContext<'file>,
    kind: NodeType,
) -> impl Iterator<Item = (Tree<'file>, NodeId)> {
    trees::with_quoted(file).flat_map(move |tree| {
        let nodes = tree.ast.of_kind(kind);
        nodes.map(move |node| (tree, node))
    })
}

pub(super) fn literal(ast: &Ast, node: NodeId) -> Option<LiteralKind> {
    let NodeKind::Expr(Expr::Constant { value, .. }) = ast.kind(node) else {
        return None;
    };
    Some(value.kind)
}

pub(super) fn name(ast: &Ast, node: NodeId) -> Option<std::borrow::Cow<'_, str>> {
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) else {
        return None;
    };
    Some(ast.identifier(*id))
}

pub(super) fn negated(ast: &Ast, node: NodeId) -> Option<NodeId> {
    let NodeKind::Expr(Expr::UnaryOp {
        op: UnaryOperator::Not,
        operand,
    }) = ast.kind(node)
    else {
        return None;
    };
    Some(*operand)
}

pub(super) fn comparison(ast: &Ast, node: NodeId) -> Option<(NodeId, CmpOperator, NodeId)> {
    let NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    }) = ast.kind(node)
    else {
        return None;
    };
    let ([op], [right]) = (ast.operators(*ops), ast.list(*comparators)) else {
        return None;
    };
    Some((*left, *op, *right))
}

pub(super) fn names_builtin(file: &FileContext<'_>, place: Place, wanted: &str) -> bool {
    let ast = file.semantic.tree(file.ast, place);
    if name(ast, place.node).is_some_and(|name| name == wanted) {
        return star_builtins::is_unbound(file, place);
    }
    let path = file.semantic.qualified_name(file.ast, place);
    path.is_some_and(|path| path.is(&format!("builtins.{wanted}")))
}
