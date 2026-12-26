use seedbed_python::{BoolOperator, Expr, NodeId, NodeKind, NodeList, TextRange, TokenKind};
use seedbed_python_ast::{Ast, Field, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::simplify_expressions::shared;
use crate::ruff::{side_effects, truthiness};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const EXPR_OR_TRUE: Rule = Rule {
    name: "expr-or-true",
    summary: "an or that a constant always decides",
    advice: "keep the deciding value",
    origin: Origin::Ruff("SIM222"),
    exempt_roles: &[],
    check: Check::File(or_true),
};

pub(super) const EXPR_AND_FALSE: Rule = Rule {
    name: "expr-and-false",
    summary: "an and that a constant always decides",
    advice: "keep the deciding value",
    origin: Origin::Ruff("SIM223"),
    exempt_roles: &[],
    check: Check::File(and_false),
};

fn or_true(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "this `or` is decided by a truthy value: drop what cannot change it";
    report(file, (BoolOperator::Or, message), found);
}

fn and_false(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "this `and` is decided by a falsy value: drop what cannot change it";
    report(file, (BoolOperator::And, message), found);
}

fn report(
    file: &FileContext<'_>,
    (wanted, message): (BoolOperator, &str),
    found: &mut Diagnostics,
) {
    for node in file.ast.of_kind(NodeType::BoolOp) {
        let NodeKind::Expr(Expr::BoolOp { op, values }) = file.ast.kind(node) else {
            continue;
        };
        if !matches!(
            (op, wanted),
            (BoolOperator::And, BoolOperator::And) | (BoolOperator::Or, BoolOperator::Or)
        ) {
            continue;
        }
        let deciding = matches!(wanted, BoolOperator::Or);
        if let Some(start) = decided_from(file, node, (*values, deciding)) {
            let end = file.ast.range(node).end;
            found.push_range(&file.place, TextRange { start, end }, message.to_owned());
        }
    }
}

fn decided_from(
    file: &FileContext<'_>,
    node: NodeId,
    (values, deciding): (NodeList, bool),
) -> Option<usize> {
    let values = file.ast.list(values);
    let mut furthest = node;
    let mut in_test = None;
    let mut truth = truthiness::of(file, Place::file(*values.first()?));
    for pair in values.windows(2) {
        let [value, next] = pair else {
            return None;
        };
        let next_truth = truthiness::of(file, Place::file(*next));
        if truth.is_none()
            && (!*in_test.get_or_insert_with(|| is_boolean_test(file, node))
                || side_effects::contains_effect(file, *value))
        {
            furthest = *next;
        } else if truth == Some(deciding) || next_truth == Some(deciding) {
            return Some(parenthesized_start(file.ast, furthest, node));
        }
        truth = next_truth;
    }
    None
}

fn is_boolean_test(file: &FileContext<'_>, node: NodeId) -> bool {
    let ast = file.ast;
    let mut node = node;
    while let Some(parent) = ast.parent(node) {
        if let NodeKind::Expr(Expr::BoolOp { .. }) = ast.kind(parent) {
            node = parent;
        } else if let NodeKind::Expr(Expr::Call { func, args, .. }) = ast.kind(parent) {
            return ast
                .list(*args)
                .first()
                .is_some_and(|first| first.0 == node.0)
                && shared::names_builtin(file, Place::file(*func), "bool");
        } else {
            return shared::negated(ast, parent).is_some()
                || matches!(
                    ast.field(node),
                    Some(Field::Test | Field::Ifs | Field::Guard)
                );
        }
    }
    false
}

fn parenthesized_start(ast: &Ast, child: NodeId, parent: NodeId) -> usize {
    let (inner, outer) = (ast.range(child), ast.range(parent));
    let tokens = ast.tokens();
    let is_code =
        |kind: TokenKind| kind != TokenKind::Comment && kind != TokenKind::NonLogicalNewline;
    let after = tokens.partition_point(|token| token.range.start < inner.end);
    let closing = tokens[after..]
        .iter()
        .filter(|token| is_code(token.kind))
        .take_while(|token| token.kind == TokenKind::Rpar && token.range.end <= outer.end)
        .count();
    let before = tokens.partition_point(|token| token.range.start < inner.start);
    let opening = tokens[..before]
        .iter()
        .rev()
        .filter(|token| is_code(token.kind))
        .take_while(|token| token.kind == TokenKind::Lpar && token.range.start >= outer.start)
        .take(closing);
    opening
        .last()
        .map_or(inner.start, |token| token.range.start)
}
