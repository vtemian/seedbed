use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::run::FileContext;

#[derive(Clone, Copy)]
pub(super) struct Imports {
    builtins: bool,
}

impl Imports {
    pub(super) fn of(file: &FileContext<'_>) -> Self {
        Self {
            builtins: file.ast.source().contains("builtins"),
        }
    }

    pub(super) fn may_be_builtin(self, ast: &Ast, node: NodeId, names: &[&str]) -> bool {
        if let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) {
            return self.builtins || names.contains(&&*ast.identifier(*id));
        }
        self.builtins && matches!(ast.kind(node), NodeKind::Expr(Expr::Attribute { .. }))
    }
}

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
