use std::borrow::Cow;
use std::collections::HashSet;

use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, TextRange};
use seedbed_python_ast::{Ast, Field};

use crate::diagnostic::Diagnostics;
use crate::message::Message;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(crate) const MAX_LINES: usize = 40;
pub(crate) const MAX_LOCALS: usize = 8;

pub(crate) const FUNCTION_SIZE: Rule = Rule {
    name: "function-size",
    summary: "a function longer than 40 lines or holding more than 8 local names",
    advice: "the function does several jobs; give each one its own function, named for what it returns",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for function in file.ast.functions() {
        let name = file.ast.function_name(function).unwrap_or_default();
        let lines = body_lines(file.ast, function);
        if lines > MAX_LINES {
            let message = Message::from(format!("{name} is "))
                .above_maximum(lines)
                .text(&format!(" lines long (at most {MAX_LINES})"));
            report(file, function, message, found);
        }
        let locals = local_names(file.ast, function).len();
        if locals > MAX_LOCALS {
            let message = Message::from(format!("{name} holds "))
                .above_maximum(locals)
                .text(&format!(" local names (at most {MAX_LOCALS})"));
            report(file, function, message, found);
        }
    }
}

fn report(file: &FileContext<'_>, function: NodeId, message: Message, found: &mut Diagnostics) {
    let subject = file.ast.dotted_name(function).unwrap_or_default();
    found.push_named(file, function, &subject, message);
}

pub(crate) fn body_lines(ast: &Ast, function: NodeId) -> usize {
    let first = ast
        .children(function)
        .find(|child| ast.field(*child) == Some(Field::Body));
    let Some(first) = first else {
        return 0;
    };
    let body = TextRange {
        start: ast.range(first).start,
        end: ast.range(function).end,
    };
    text_lines(ast, body)
}

pub(crate) fn text_lines(ast: &Ast, range: TextRange) -> usize {
    ast.text(range)
        .split(['\n', '\r'])
        .filter(|line| !line.trim().is_empty())
        .count()
}

pub(crate) fn local_names(ast: &Ast, function: NodeId) -> HashSet<Cow<'_, str>> {
    let mut names = HashSet::new();
    let mut waiting: Vec<NodeId> = ast
        .children(function)
        .filter(|child| ast.field(*child) == Some(Field::Body))
        .collect();
    while let Some(node) = waiting.pop() {
        if ast.opens_scope(node) || is_comprehension(ast.kind(node)) {
            continue;
        }
        if let NodeKind::Expr(Expr::Name {
            id,
            ctx: ExprContext::Store,
        }) = ast.kind(node)
        {
            names.insert(ast.identifier(*id));
        }
        waiting.extend(ast.children(node));
    }
    names
}

fn is_comprehension(kind: &NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Expr(
            Expr::ListComp { .. }
                | Expr::SetComp { .. }
                | Expr::DictComp { .. }
                | Expr::GeneratorExp { .. }
        )
    )
}
