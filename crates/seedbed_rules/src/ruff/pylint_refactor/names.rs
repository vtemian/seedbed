use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

pub(super) fn callable(ast: &Ast, node: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(node) {
        return *func;
    }
    node
}

pub(super) fn written(ast: &Ast, node: NodeId) -> String {
    let words: Vec<&str> = ast.text(ast.range(node)).split_whitespace().collect();
    words.join(" ")
}

pub(super) fn functions(ast: &Ast) -> impl Iterator<Item = NodeId> + use<'_> {
    ast.of_kinds(&[NodeType::FunctionDef, NodeType::AsyncFunctionDef])
}
