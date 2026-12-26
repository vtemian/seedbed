use seedbed_python::{CmpOperator, Expr, LiteralKind, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::literals;
use crate::ruff::trees::{self, Tree};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const TRUE_FALSE_COMPARISON: Rule = Rule {
    name: "true-false-comparison",
    summary: "a comparison with True or False by == or !=",
    advice: "test the value itself",
    origin: Origin::Ruff("E712"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kind(NodeType::Compare) {
            check_comparison(file, (tree, node), found);
        }
    }
}

fn check_comparison(
    file: &FileContext<'_>,
    (tree, node): (Tree<'_>, NodeId),
    found: &mut Diagnostics,
) {
    let NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    }) = tree.ast.kind(node)
    else {
        return;
    };
    let ops = tree.ast.operators(*ops);
    let comparators = tree.ast.list(*comparators);
    let mut report = |op: CmpOperator, value: bool| {
        let message = format!("avoid comparisons with `{op}` `{value}`", op = symbol(op));
        found.push_range(&file.place, tree.range(node), message);
    };
    if let (Some(op), Some(first)) = (ops.first(), comparators.first())
        && is_equality(*op)
        && !literals::is_constant_non_singleton(tree.ast, *first)
        && let Some(value) = boolean(tree.ast, *left)
    {
        report(*op, value);
    }
    let mut before = *left;
    for (op, after) in ops.iter().zip(comparators) {
        if !literals::is_constant_non_singleton(tree.ast, before)
            && is_equality(*op)
            && let Some(value) = boolean(tree.ast, *after)
            && !(matches!(op, CmpOperator::Eq) && boolean(tree.ast, before) == Some(value))
        {
            report(*op, value);
        }
        before = *after;
    }
}

fn is_equality(op: CmpOperator) -> bool {
    matches!(op, CmpOperator::Eq | CmpOperator::NotEq)
}

fn symbol(op: CmpOperator) -> &'static str {
    if matches!(op, CmpOperator::Eq) {
        "=="
    } else {
        "!="
    }
}

fn boolean(ast: &Ast, node: NodeId) -> Option<bool> {
    let NodeKind::Expr(Expr::Constant { value, .. }) = ast.kind(node) else {
        return None;
    };
    match value.kind {
        LiteralKind::True => Some(true),
        LiteralKind::False => Some(false),
        LiteralKind::Int
        | LiteralKind::Float
        | LiteralKind::Complex
        | LiteralKind::Str
        | LiteralKind::Bytes
        | LiteralKind::None
        | LiteralKind::Ellipsis => None,
    }
}
