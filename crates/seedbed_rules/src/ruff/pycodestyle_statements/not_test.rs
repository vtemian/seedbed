use seedbed_python::{CmpOperator, Expr, NodeKind, UnaryOperator};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::trees;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const NOT_IN_TEST: Rule = Rule {
    name: "not-in-test",
    summary: "not applied to an in test",
    advice: "use not in",
    origin: Origin::Ruff("E713"),
    exempt_roles: &[],
    check: Check::File(not_in),
};

pub(super) const NOT_IS_TEST: Rule = Rule {
    name: "not-is-test",
    summary: "not applied to an is test",
    advice: "use is not",
    origin: Origin::Ruff("E714"),
    exempt_roles: &[],
    check: Check::File(not_is),
};

fn not_in(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "test for membership should be `not in`";
    report(file, (CmpOperator::In, message), found);
}

fn not_is(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "test for object identity should be `is not`";
    report(file, (CmpOperator::Is, message), found);
}

fn report(file: &FileContext<'_>, (wanted, message): (CmpOperator, &str), found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kind(NodeType::UnaryOp) {
            let NodeKind::Expr(Expr::UnaryOp {
                op: UnaryOperator::Not,
                operand,
            }) = tree.ast.kind(node)
            else {
                continue;
            };
            let NodeKind::Expr(Expr::Compare { ops, .. }) = tree.ast.kind(*operand) else {
                continue;
            };
            let only = match tree.ast.operators(*ops) {
                [only] => Some(*only),
                [] | [_, _, ..] => None,
            };
            if only.is_some_and(|only| same(only, wanted)) {
                found.push_range(&file.place, tree.range(*operand), message.to_owned());
            }
        }
    }
}

fn same(left: CmpOperator, right: CmpOperator) -> bool {
    matches!(
        (left, right),
        (CmpOperator::In, CmpOperator::In) | (CmpOperator::Is, CmpOperator::Is)
    )
}
