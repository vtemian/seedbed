use std::borrow::Cow;
use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, Field};

use crate::diagnostic::Diagnostics;
use crate::house::spacing::starts_on_next_line;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(crate) const BLOCK_SPACING: Rule = Rule {
    name: "block-spacing",
    summary: "a block with no blank line above it or below it",
    advice: "separate a block from its neighbours with one blank line",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

const ABOVE: &str = "this block needs a blank line above it";
const BELOW: &str = "this needs a blank line above it, the block ended";

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.nodes() {
        for block in file.ast.blocks(node) {
            for pair in block.statements.windows(2) {
                check_pair(file, pair[0], pair[1], found);
            }
        }
    }
}

fn check_pair(file: &FileContext<'_>, earlier: NodeId, later: NodeId, found: &mut Diagnostics) {
    let ended = is_block(file.ast.kind(earlier));
    let opens = is_block(file.ast.kind(later));
    if !(ended || opens) || !starts_on_next_line(file.ast, earlier, later) {
        return;
    }
    if opens && !feeds(file.ast, earlier, later) {
        report(file, later, ABOVE, found);
    }
    if ended {
        report(file, later, BELOW, found);
    }
}

fn report(file: &FileContext<'_>, statement: NodeId, message: &str, found: &mut Diagnostics) {
    let range = TextRange {
        start: file.ast.statement_start(statement),
        end: file.ast.range(statement).end,
    };
    let subject = file.ast.enclosing_dotted_name(statement);
    let message = message.to_owned();
    found.push_range_within(&file.place, range, subject.as_deref(), message);
}

fn is_block(kind: &NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Stmt(
            Stmt::If { .. }
                | Stmt::For { .. }
                | Stmt::AsyncFor { .. }
                | Stmt::While { .. }
                | Stmt::Try { .. }
                | Stmt::TryStar { .. }
                | Stmt::With { .. }
                | Stmt::AsyncWith { .. }
                | Stmt::Match { .. }
        )
    )
}

fn feeds(ast: &Ast, earlier: NodeId, block: NodeId) -> bool {
    let assigned = names_under(ast, targets(ast, earlier));
    if assigned.is_empty() {
        return false;
    }
    let read = names_under(ast, header(ast, block));
    !assigned.is_disjoint(&read)
}

fn targets(ast: &Ast, statement: NodeId) -> Vec<NodeId> {
    let assigns = matches!(
        ast.kind(statement),
        NodeKind::Stmt(Stmt::Assign { .. } | Stmt::AnnAssign { .. } | Stmt::AugAssign { .. })
    );
    if !assigns {
        return Vec::new();
    }
    ast.children(statement)
        .filter(|child| matches!(ast.field(*child), Some(Field::Targets | Field::Target)))
        .collect()
}

fn header(ast: &Ast, block: NodeId) -> Vec<NodeId> {
    let mut found = Vec::new();
    for child in ast.children(block) {
        match ast.field(child) {
            Some(Field::Test | Field::Iter | Field::Subject) => found.push(child),
            Some(Field::Items) => found.extend(
                ast.children(child)
                    .filter(|part| ast.field(*part) == Some(Field::ContextExpr)),
            ),
            Some(_) | None => {}
        }
    }
    found
}

fn names_under(ast: &Ast, mut waiting: Vec<NodeId>) -> HashSet<Cow<'_, str>> {
    let mut names = HashSet::new();
    while let Some(node) = waiting.pop() {
        if let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) {
            names.insert(ast.identifier(*id));
        }
        waiting.extend(ast.children(node));
    }
    names
}
