use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ASSERT_TUPLE: Rule = Rule {
    name: "assert-tuple",
    summary: "an assert on a non-empty tuple",
    advice: "assert the condition and pass the message after a comma",
    origin: Origin::Ruff("F631"),
    exempt_roles: &[],
    check: Check::File(check_assert_tuple),
};

pub(super) const IF_TUPLE: Rule = Rule {
    name: "if-tuple",
    summary: "an if on a non-empty tuple",
    advice: "test the condition without the tuple",
    origin: Origin::Ruff("F634"),
    exempt_roles: &[],
    check: Check::File(check_if_tuple),
};

fn check_assert_tuple(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::Assert) {
        if let NodeKind::Stmt(Stmt::Assert { test, .. }) = file.ast.kind(node)
            && is_filled_tuple(file.ast, *test)
        {
            let message = "assert on a non-empty tuple is always true";
            found.push(file, node, message.to_owned());
        }
    }
}

fn check_if_tuple(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::If) {
        if let NodeKind::Stmt(Stmt::If { test, .. }) = file.ast.kind(node)
            && is_filled_tuple(file.ast, *test)
        {
            let message = "if on a tuple is always true";
            found.push(file, *test, message.to_owned());
        }
    }
}

fn is_filled_tuple(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Tuple { elts, .. }) if elts.len > 0)
}
