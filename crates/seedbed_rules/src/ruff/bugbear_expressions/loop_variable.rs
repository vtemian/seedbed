use std::collections::{HashMap, HashSet};

use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;

use super::shared;
use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const INTROSPECTION: &[&str] = &[
    "builtins.locals",
    "builtins.globals",
    "builtins.vars",
    "builtins.exec",
    "builtins.eval",
];

pub(super) const UNUSED_LOOP_CONTROL_VARIABLE: Rule = Rule {
    name: "unused-loop-control-variable",
    summary: "a loop variable that the loop body never reads",
    advice: "start the name with an underscore",
    origin: Origin::Ruff("B007"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for statement in file.ast.of_kinds(&[NodeType::For, NodeType::AsyncFor]) {
        let NodeKind::Stmt(Stmt::For { target, body, .. } | Stmt::AsyncFor { target, body, .. }) =
            file.ast.kind(statement)
        else {
            continue;
        };
        let mut unused = stored_names(file, *target);
        if unused.is_empty() {
            continue;
        }
        let used = names_in(file, file.ast.list(*body));
        unused.retain(|name, _| !used.contains(name));
        if unused.is_empty() {
            continue;
        }
        let verb = if reads_namespace(file, file.ast.list(*body)) {
            "may not be"
        } else {
            "is not"
        };
        for (name, node) in unused {
            let message = format!("loop control variable `{name}` {verb} used within loop body");
            found.push(file, node, message);
        }
    }
}

fn stored_names(file: &FileContext<'_>, target: NodeId) -> HashMap<String, NodeId> {
    let mut found = HashMap::new();
    for node in shared::descendants(file.ast, &[target]) {
        if let NodeKind::Expr(Expr::Name {
            id,
            ctx: ExprContext::Store,
        }) = file.ast.kind(node)
        {
            let name = file.ast.identifier(*id);
            if !binding_facts::is_dummy(&name) {
                found.insert(name.into_owned(), node);
            }
        }
    }
    found
}

fn names_in(file: &FileContext<'_>, body: &[NodeId]) -> HashSet<String> {
    shared::descendants(file.ast, body)
        .filter_map(|node| {
            let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(node) else {
                return None;
            };
            Some(file.ast.identifier(*id).into_owned())
        })
        .collect()
}

fn reads_namespace(file: &FileContext<'_>, body: &[NodeId]) -> bool {
    shared::descendants(file.ast, body).any(|node| {
        let Some((func, _, _)) = shared::call_parts(file.ast, node) else {
            return false;
        };
        matches!(file.ast.kind(func), NodeKind::Expr(Expr::Name { .. }))
            && INTROSPECTION
                .iter()
                .any(|path| shared::is_named(file, func, path))
    })
}
