use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::trees;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_SPREAD: Rule = Rule {
    name: "unnecessary-spread",
    summary: "a dict literal spread into a dict",
    advice: "write the entries directly",
    origin: Origin::Ruff("PIE800"),
    exempt_roles: &[],
    check: Check::File(check_spreads),
};

pub(super) const REIMPLEMENTED_CONTAINER_BUILTIN: Rule = Rule {
    name: "reimplemented-container-builtin",
    summary: "a lambda that returns an empty list or dict",
    advice: "use list or dict",
    origin: Origin::Ruff("PIE807"),
    exempt_roles: &[],
    check: Check::File(check_lambdas),
};

fn check_spreads(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kind(NodeType::Dict) {
            let NodeKind::Expr(Expr::Dict { keys, values }) = tree.ast.kind(node) else {
                continue;
            };
            let pairs = tree
                .ast
                .optional_list(*keys)
                .iter()
                .zip(tree.ast.list(*values));
            let spread = pairs.filter(|(key, value)| {
                key.is_none() && matches!(tree.ast.kind(**value), NodeKind::Expr(Expr::Dict { .. }))
            });
            for (_, value) in spread {
                let message = "unnecessary spread of a dict literal".to_owned();
                found.push_range(&file.place, tree.range(*value), message);
            }
        }
    }
}

fn check_lambdas(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kind(NodeType::Lambda) {
            let Some(container) = container(tree.ast, node) else {
                continue;
            };
            let message = format!("prefer {container} over a useless lambda");
            found.push_range(&file.place, tree.range(node), message);
        }
    }
}

fn container(ast: &Ast, lambda: NodeId) -> Option<&'static str> {
    let NodeKind::Expr(Expr::Lambda { args, body }) = ast.kind(lambda) else {
        return None;
    };
    if ast.children(*args).next().is_some() {
        return None;
    }
    let kind = ast.kind(*body);
    if matches!(kind, NodeKind::Expr(Expr::List { elts, .. }) if elts.len == 0) {
        return Some("list");
    }
    matches!(kind, NodeKind::Expr(Expr::Dict { keys, .. }) if keys.len == 0).then_some("dict")
}
