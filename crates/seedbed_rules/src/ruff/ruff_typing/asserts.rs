use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::resolved_names;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ASSERT_PRINT: Rule = Rule {
    name: "assert-with-print-message",
    summary: "an assert message that is a print call",
    advice: "pass the message itself",
    origin: Origin::Ruff("RUF030"),
    exempt_roles: &[],
    check: Check::File(check_print),
};

pub(super) const ASSERT_LITERAL: Rule = Rule {
    name: "invalid-assert-message-literal-argument",
    summary: "an assert message that is a literal other than a string",
    advice: "write the message as a string",
    origin: Origin::Ruff("RUF040"),
    exempt_roles: &[],
    check: Check::File(check_literal),
};

fn messages(file: &FileContext<'_>) -> impl Iterator<Item = NodeId> {
    let ast = file.ast;
    ast.of_kind(NodeType::Assert).filter_map(move |statement| {
        let NodeKind::Stmt(Stmt::Assert { msg, .. }) = ast.kind(statement) else {
            return None;
        };
        *msg
    })
}

fn check_print(file: &FileContext<'_>, found: &mut Diagnostics) {
    for message in messages(file) {
        let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(message) else {
            continue;
        };
        if resolved_names::is_builtin_named(file, Place::file(*func), "print") {
            found.push(file, message, "`print()` in an assert message".to_owned());
        }
    }
}

fn check_literal(file: &FileContext<'_>, found: &mut Diagnostics) {
    for message in messages(file) {
        let NodeKind::Expr(Expr::Constant { value, .. }) = file.ast.kind(message) else {
            continue;
        };
        if !matches!(value.kind, LiteralKind::Str) {
            found.push(
                file,
                message,
                "non-string literal used as an assert message".to_owned(),
            );
        }
    }
}
