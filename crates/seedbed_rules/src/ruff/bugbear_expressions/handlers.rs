use std::collections::{BTreeSet, HashSet};

use seedbed_python::{ExceptHandler, Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use super::shared;
use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const REDUNDANT_TUPLE_IN_EXCEPTION_HANDLER: Rule = Rule {
    name: "redundant-tuple-in-exception-handler",
    summary: "a tuple of one exception in an except clause",
    advice: "name the exception without the tuple",
    origin: Origin::Ruff("B013"),
    exempt_roles: &[],
    check: Check::File(check_redundant),
};

pub(super) const DUPLICATE_HANDLER_EXCEPTION: Rule = Rule {
    name: "duplicate-handler-exception",
    summary: "the same exception twice in one except clause",
    advice: "list each exception once",
    origin: Origin::Ruff("B014"),
    exempt_roles: &[],
    check: Check::File(check_duplicate),
};

fn caught_tuples(ast: &Ast) -> impl Iterator<Item = (NodeId, &[NodeId])> {
    ast.of_kind(NodeType::ExceptHandler).filter_map(|handler| {
        let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { type_, .. }) = ast.kind(handler)
        else {
            return None;
        };
        let caught = (*type_)?;
        let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(caught) else {
            return None;
        };
        Some((caught, ast.list(*elts)))
    })
}

fn check_redundant(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (caught, elements) in caught_tuples(file.ast) {
        let [element] = elements else {
            continue;
        };
        if !matches!(
            file.ast.kind(*element),
            NodeKind::Expr(Expr::Starred { .. })
        ) {
            let message = "a length-one tuple literal is redundant in exception handlers";
            found.push(file, caught, message.to_owned());
        }
    }
}

fn check_duplicate(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (caught, elements) in caught_tuples(file.ast) {
        let mut seen = HashSet::new();
        let mut twice = BTreeSet::new();
        for name in elements
            .iter()
            .filter_map(|node| shared::dotted(file.ast, *node))
        {
            if !seen.insert(name.clone()) {
                twice.insert(name);
            }
        }
        if twice.is_empty() {
            continue;
        }
        let plural = if twice.len() == 1 { "" } else { "s" };
        let names: Vec<String> = twice.iter().map(|name| format!("`{name}`")).collect();
        let message = format!(
            "exception handler with duplicate exception{plural}: {}",
            names.join(", ")
        );
        found.push(file, caught, message);
    }
}
