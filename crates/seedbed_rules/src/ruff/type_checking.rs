use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Field, NodeType};
use seedbed_python_semantic::Place;

use crate::ruff::if_chain;
use crate::run::FileContext;

pub(super) fn is_inside(file: &FileContext<'_>, node: NodeId) -> bool {
    let ast = file.ast;
    if ast.of_kind(NodeType::If).next().is_none() {
        return false;
    }
    let mut child = node;
    while let Some(parent) = ast.parent(child) {
        if ast.field(child) == Some(Field::Body) && is_guard(file, parent) {
            return true;
        }
        child = parent;
    }
    false
}

pub(super) fn is_guard(file: &FileContext<'_>, statement: NodeId) -> bool {
    let NodeKind::Stmt(Stmt::If { test, .. }) = file.ast.kind(statement) else {
        return false;
    };
    !if_chain::is_elif(file.ast, statement) && is_test(file, *test)
}

pub(super) fn is_test(file: &FileContext<'_>, test: NodeId) -> bool {
    let kind = file.ast.kind(test);
    if let NodeKind::Expr(Expr::Attribute { attr, .. }) = kind {
        return file.ast.identifier(*attr) == "TYPE_CHECKING";
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = kind else {
        return false;
    };
    file.ast.identifier(*id) == "TYPE_CHECKING"
        || file
            .semantic
            .qualified_name(file.ast, Place::file(test))
            .is_some_and(|name| {
                name.is("typing.TYPE_CHECKING") || name.is("typing_extensions.TYPE_CHECKING")
            })
}
