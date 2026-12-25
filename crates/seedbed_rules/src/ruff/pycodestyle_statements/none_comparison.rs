use seedbed_python::{CmpOperator, Expr, NodeId, NodeKind};
use seedbed_python_ast::Ast;

use crate::diagnostic::Diagnostics;
use crate::ruff::literals;
use crate::ruff::trees::{self, Tree};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const NONE_COMPARISON: Rule = Rule {
    name: "none-comparison",
    summary: "a comparison with None by == or !=",
    advice: "test identity: is None or is not None",
    origin: Origin::Ruff("E711"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for node in tree.ast.nodes() {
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
    let mut bad = none_on_the_left(tree.ast, *left, (ops, comparators));
    let mut before = *left;
    for (op, after) in ops.iter().zip(comparators) {
        if !literals::is_constant_non_singleton(tree.ast, before)
            && literals::is_none(tree.ast, *after)
        {
            bad.push((*after, *op));
        }
        before = *after;
    }
    for (none, op) in bad {
        if let Some(message) = message(op) {
            found.push_range(&file.place, tree.range(none), message.to_owned());
        }
    }
}

fn none_on_the_left(
    ast: &Ast,
    left: NodeId,
    (ops, comparators): (&[CmpOperator], &[NodeId]),
) -> Vec<(NodeId, CmpOperator)> {
    let (Some(op), Some(first)) = (ops.first(), comparators.first()) else {
        return Vec::new();
    };
    if literals::is_none(ast, left) && !literals::is_constant_non_singleton(ast, *first) {
        return vec![(left, *op)];
    }
    Vec::new()
}

fn message(op: CmpOperator) -> Option<&'static str> {
    match op {
        CmpOperator::Eq => Some("comparison to None should be `is None`"),
        CmpOperator::NotEq => Some("comparison to None should be `is not None`"),
        CmpOperator::Lt
        | CmpOperator::LtE
        | CmpOperator::Gt
        | CmpOperator::GtE
        | CmpOperator::Is
        | CmpOperator::IsNot
        | CmpOperator::In
        | CmpOperator::NotIn => None,
    }
}
