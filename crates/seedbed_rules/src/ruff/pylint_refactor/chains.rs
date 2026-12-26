use seedbed_python::{BoolOperator, CmpOperator, Expr, NodeId, NodeKind, TextRange};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::trees;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const BOOLEAN_CHAINED_COMPARISON: Rule = Rule {
    name: "boolean-chained-comparison",
    summary: "two comparisons joined by and that can be one chain",
    advice: "write one chained comparison: a < b < c",
    origin: Origin::Ruff("PLR1716"),
    exempt_roles: &[],
    check: Check::File(check_boolean_chained_comparison),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Direction {
    Below,
    Above,
}

fn check_boolean_chained_comparison(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kind(NodeType::BoolOp) {
            for (left, right) in chains(tree.ast, node) {
                let range = TextRange {
                    start: tree.range(left).start,
                    end: tree.range(right).end,
                };
                let message = "boolean comparison chain can be simplified".to_owned();
                found.push_range(&file.place, range, message);
            }
        }
    }
}

fn chains(ast: &Ast, node: NodeId) -> Vec<(NodeId, NodeId)> {
    let NodeKind::Expr(Expr::BoolOp {
        op: BoolOperator::And,
        values,
    }) = ast.kind(node)
    else {
        return Vec::new();
    };
    let values = ast.list(*values);
    let is_comparison =
        |value: &NodeId| matches!(ast.kind(*value), NodeKind::Expr(Expr::Compare { .. }));
    if !values.iter().all(is_comparison) {
        return Vec::new();
    }
    let pairs = values.windows(2).filter_map(|pair| match pair {
        [left, right] => joins(ast, *left, *right).then_some((*left, *right)),
        _ => None,
    });
    pairs.collect()
}

fn joins(ast: &Ast, left: NodeId, right: NodeId) -> bool {
    let (
        NodeKind::Expr(Expr::Compare {
            ops: first,
            comparators,
            ..
        }),
        NodeKind::Expr(Expr::Compare {
            left: start,
            ops: second,
            ..
        }),
    ) = (ast.kind(left), ast.kind(right))
    else {
        return false;
    };
    let Some(end) = ast.list(*comparators).last() else {
        return false;
    };
    let (NodeKind::Expr(Expr::Name { id: end, .. }), NodeKind::Expr(Expr::Name { id: start, .. })) =
        (ast.kind(*end), ast.kind(*start))
    else {
        return false;
    };
    let mut ops = ast.operators(*first).iter().chain(ast.operators(*second));
    let leading = ops.next().and_then(|op| direction(*op));
    leading.is_some()
        && ops.all(|op| direction(*op) == leading)
        && ast.identifier(*end) == ast.identifier(*start)
}

fn direction(op: CmpOperator) -> Option<Direction> {
    match op {
        CmpOperator::Lt | CmpOperator::LtE => Some(Direction::Below),
        CmpOperator::Gt | CmpOperator::GtE => Some(Direction::Above),
        CmpOperator::Eq
        | CmpOperator::NotEq
        | CmpOperator::Is
        | CmpOperator::IsNot
        | CmpOperator::In
        | CmpOperator::NotIn => None,
    }
}
