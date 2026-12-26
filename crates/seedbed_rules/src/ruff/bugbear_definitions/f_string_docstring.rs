use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const F_STRING_DOCSTRING: Rule = Rule {
    name: "f-string-docstring",
    summary: "an f-string used as a docstring",
    advice: "write a plain string: f-strings are not docstrings",
    origin: Origin::Ruff("B021"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let definitions = file.ast.of_kinds(&[
        NodeType::FunctionDef,
        NodeType::AsyncFunctionDef,
        NodeType::ClassDef,
    ]);
    for owner in std::iter::once(file.ast.root()).chain(definitions) {
        check_body(file, owner, found);
    }
}

fn check_body(file: &FileContext<'_>, owner: NodeId, found: &mut Diagnostics) {
    let ast = file.ast;
    let Some(first) = ast
        .children(owner)
        .find(|child| ast.field(*child) == Some(seedbed_python_ast::Field::Body))
    else {
        return;
    };
    let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(first) else {
        return;
    };
    if matches!(ast.kind(*value), NodeKind::Expr(Expr::JoinedStr { .. })) {
        let message = "f-string used as a docstring is not interpreted as one";
        found.push(file, first, message.to_owned());
    }
}
