use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::simplify_expressions::shared;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const IF_EXPR_WITH_TRUE_FALSE: Rule = Rule {
    name: "if-expr-with-true-false",
    summary: "True if test else False",
    advice: "use bool(test) or the comparison",
    origin: Origin::Ruff("SIM210"),
    exempt_roles: &[],
    check: Check::File(true_false),
};

pub(super) const IF_EXPR_WITH_FALSE_TRUE: Rule = Rule {
    name: "if-expr-with-false-true",
    summary: "False if test else True",
    advice: "use not test",
    origin: Origin::Ruff("SIM211"),
    exempt_roles: &[],
    check: Check::File(false_true),
};

pub(super) const IF_EXPR_WITH_TWISTED_ARMS: Rule = Rule {
    name: "if-expr-with-twisted-arms",
    summary: "a conditional expression with a negated test and swapped arms",
    advice: "test the name itself",
    origin: Origin::Ruff("SIM212"),
    exempt_roles: &[],
    check: Check::File(twisted),
};

type Arms = (NodeId, NodeId, NodeId);

fn report(
    file: &FileContext<'_>,
    message: &str,
    found: &mut Diagnostics,
    is_wanted: fn(&Ast, Arms) -> bool,
) {
    for (tree, node) in shared::of_kind(file, NodeType::IfExp) {
        let NodeKind::Expr(Expr::IfExp { test, body, orelse }) = tree.ast.kind(node) else {
            continue;
        };
        if is_wanted(tree.ast, (*test, *body, *orelse)) {
            found.push_range(&file.place, tree.range(node), message.to_owned());
        }
    }
}

fn true_false(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "use `bool(...)` or the comparison instead of `True if ... else False`";
    report(file, message, found, |ast, (_, body, orelse)| {
        matches!(shared::literal(ast, body), Some(LiteralKind::True))
            && matches!(shared::literal(ast, orelse), Some(LiteralKind::False))
    });
}

fn false_true(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "use `not ...` instead of `False if ... else True`";
    report(file, message, found, |ast, (_, body, orelse)| {
        matches!(shared::literal(ast, body), Some(LiteralKind::False))
            && matches!(shared::literal(ast, orelse), Some(LiteralKind::True))
    });
}

fn twisted(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "swap the arms and drop the `not` from the test";
    report(file, message, found, |ast, (test, _, orelse)| {
        let tested = shared::negated(ast, test).and_then(|operand| shared::name(ast, operand));
        tested.is_some() && tested == shared::name(ast, orelse)
    });
}
