use seedbed_python::{BoolOperator, Expr, NodeId, NodeKind, TokenKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::{comparable, sites};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const CHAINED: Rule = Rule {
    name: "parenthesize-chained-operators",
    summary: "and mixed into or without parentheses",
    advice: "parenthesize the and",
    origin: Origin::Ruff("RUF021"),
    exempt_roles: &[],
    check: Check::File(check_chained),
};

pub(super) const USELESS_IF: Rule = Rule {
    name: "useless-if-else",
    summary: "a conditional expression whose branches are equal",
    advice: "write the value alone",
    origin: Origin::Ruff("RUF034"),
    exempt_roles: &[],
    check: Check::File(check_useless),
};

fn check_chained(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::BoolOp) {
        let NodeKind::Expr(Expr::BoolOp {
            op: BoolOperator::Or,
            values,
        }) = site.ast.kind(site.node)
        else {
            continue;
        };
        for value in site.ast.list(*values) {
            let is_and = matches!(
                site.ast.kind(*value),
                NodeKind::Expr(Expr::BoolOp {
                    op: BoolOperator::And,
                    ..
                })
            );
            if is_and && !is_parenthesized(site.ast, *value, site.node) {
                found.push_range(
                    &file.place,
                    site.range(*value),
                    "parenthesize the `a and b` expression within `or`".to_owned(),
                );
            }
        }
    }
}

fn is_parenthesized(ast: &Ast, node: NodeId, parent: NodeId) -> bool {
    let start = ast.range(node).start;
    let tokens = ast.tokens();
    let next = tokens.partition_point(|token| token.range.start < start);
    let before = tokens
        .get(..next)
        .unwrap_or_default()
        .iter()
        .rev()
        .find(|token| {
            !matches!(
                token.kind,
                TokenKind::Comment | TokenKind::NonLogicalNewline
            )
        });
    before.is_some_and(|token| {
        token.kind == TokenKind::Lpar && token.range.start >= ast.range(parent).start
    })
}

fn check_useless(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::IfExp) {
        let NodeKind::Expr(Expr::IfExp { body, orelse, .. }) = site.ast.kind(site.node) else {
            continue;
        };
        if comparable::same(site.ast, *body, *orelse) {
            found.push_range(
                &file.place,
                site.range(site.node),
                "useless `if`-`else` condition".to_owned(),
            );
        }
    }
}
