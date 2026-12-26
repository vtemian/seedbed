use std::collections::HashMap;

use seedbed_python::{BoolOperator, Expr, NodeId, NodeKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::side_effects;
use crate::ruff::simplify_expressions::shared;
use crate::ruff::trees::Tree;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const EXPR_AND_NOT_EXPR: Rule = Rule {
    name: "expr-and-not-expr",
    summary: "a name and its negation joined by and",
    advice: "write False",
    origin: Origin::Ruff("SIM220"),
    exempt_roles: &[],
    check: Check::File(and_not),
};

pub(super) const EXPR_OR_NOT_EXPR: Rule = Rule {
    name: "expr-or-not-expr",
    summary: "a name and its negation joined by or",
    advice: "write True",
    origin: Origin::Ruff("SIM221"),
    exempt_roles: &[],
    check: Check::File(or_not),
};

fn and_not(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "a name `and` its negation is always `False`";
    report(file, (BoolOperator::And, message), found);
}

fn or_not(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "a name `or` its negation is always `True`";
    report(file, (BoolOperator::Or, message), found);
}

fn report(
    file: &FileContext<'_>,
    (wanted, message): (BoolOperator, &str),
    found: &mut Diagnostics,
) {
    for (tree, node) in shared::of_kind(file, NodeType::BoolOp) {
        let NodeKind::Expr(Expr::BoolOp { op, values }) = tree.ast.kind(node) else {
            continue;
        };
        if !matches!(
            (op, wanted),
            (BoolOperator::And, BoolOperator::And) | (BoolOperator::Or, BoolOperator::Or)
        ) {
            continue;
        }
        let pairs = contradictions(tree, tree.ast.list(*values));
        if pairs == 0 || has_effect(file, tree, node) {
            continue;
        }
        for _ in 0..pairs {
            found.push_range(&file.place, tree.range(node), message.to_owned());
        }
    }
}

fn contradictions(tree: Tree<'_>, values: &[NodeId]) -> usize {
    let ast = tree.ast;
    let mut negated = values
        .iter()
        .filter_map(|value| shared::negated(ast, *value))
        .filter_map(|operand| shared::name(ast, operand))
        .peekable();
    if negated.peek().is_none() {
        return 0;
    }
    let mut written = HashMap::new();
    for name in values.iter().filter_map(|value| shared::name(ast, *value)) {
        *written.entry(name).or_insert(0) += 1;
    }
    negated.filter_map(|name| written.get(&name)).sum()
}

fn has_effect(file: &FileContext<'_>, tree: Tree<'_>, node: NodeId) -> bool {
    side_effects::contains_effect_at(file, tree.place(node))
}
