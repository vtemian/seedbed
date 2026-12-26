use seedbed_python::{NodeId, NodeKind, Stmt, TextRange, TokenKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const USELESS_ELSE_ON_LOOP: Rule = Rule {
    name: "useless-else-on-loop",
    summary: "an else clause on a loop that never breaks",
    advice: "remove the else and dedent its body",
    origin: Origin::Ruff("PLW0120"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for statement in ast.of_kinds(&[NodeType::For, NodeType::AsyncFor, NodeType::While]) {
        let NodeKind::Stmt(
            Stmt::For { body, orelse, .. }
            | Stmt::AsyncFor { body, orelse, .. }
            | Stmt::While { body, orelse, .. },
        ) = ast.kind(statement)
        else {
            continue;
        };
        if orelse.len == 0 || exits_early(ast, ast.list(*body)) {
            continue;
        }
        let Some(last) = ast.list(*body).last() else {
            continue;
        };
        if let Some(keyword) = else_after(ast, ast.range(*last).end) {
            let message = "`else` clause on loop without a `break` statement".to_owned();
            found.push_range(&file.place, keyword, message);
        }
    }
}

fn else_after(ast: &Ast, start: usize) -> Option<TextRange> {
    let tokens = ast.tokens();
    let from = tokens.partition_point(|token| token.range.start < start);
    let rest = tokens.get(from..)?;
    let found = rest.iter().find(|token| token.kind == TokenKind::KwElse);
    found.map(|token| token.range)
}

fn exits_early(ast: &Ast, body: &[NodeId]) -> bool {
    let mut waiting = body.to_vec();
    while let Some(node) = waiting.pop() {
        if matches!(ast.kind(node), NodeKind::Stmt(Stmt::Break)) {
            return true;
        }
        if let NodeKind::Stmt(
            Stmt::For { orelse, .. } | Stmt::AsyncFor { orelse, .. } | Stmt::While { orelse, .. },
        ) = ast.kind(node)
        {
            waiting.extend(ast.list(*orelse));
        } else if !ast.opens_scope(node) {
            waiting.extend(ast.children(node));
        }
    }
    false
}
