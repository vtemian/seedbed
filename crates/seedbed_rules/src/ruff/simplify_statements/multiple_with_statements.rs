use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::if_chain;
use crate::ruff::seen_name;
use crate::ruff::sites;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MULTIPLE_WITH_STATEMENTS: Rule = Rule {
    name: "multiple-with-statements",
    summary: "a with statement whose body is another with",
    advice: "list both context managers in one with",
    origin: Origin::Ruff("SIM117"),
    exempt_roles: &[],
    check: Check::File(check),
};

const STANDALONE: &[&str] = &[
    "asyncio.timeout",
    "asyncio.timeout_at",
    "anyio.CancelScope",
    "anyio.fail_after",
    "anyio.move_on_after",
    "trio.fail_after",
    "trio.fail_at",
    "trio.move_on_after",
    "trio.move_on_at",
];

struct With<'ast> {
    is_async: bool,
    items: &'ast [NodeId],
    body: &'ast [NodeId],
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kinds(&[NodeType::With, NodeType::AsyncWith]) {
        if !is_mergeable(file, node) {
            continue;
        }
        let parent = if_chain::statement_parent(file.ast, node);
        if parent.is_some_and(|parent| is_mergeable(file, parent)) {
            continue;
        }
        let message = "list both context managers in one with statement";
        found.push(file, node, message.to_owned());
    }
}

fn parts(ast: &Ast, node: NodeId) -> Option<With<'_>> {
    let kind = ast.kind(node);
    let NodeKind::Stmt(Stmt::With { items, body, .. } | Stmt::AsyncWith { items, body, .. }) = kind
    else {
        return None;
    };
    let is_async = matches!(kind, NodeKind::Stmt(Stmt::AsyncWith { .. }));
    Some(With {
        is_async,
        items: ast.list(*items),
        body: ast.list(*body),
    })
}

fn is_mergeable(file: &FileContext<'_>, node: NodeId) -> bool {
    let Some(outer) = parts(file.ast, node) else {
        return false;
    };
    let [only] = outer.body else {
        return false;
    };
    let Some(inner) = parts(file.ast, *only) else {
        return false;
    };
    outer.is_async == inner.is_async
        && !is_standalone(file, outer.items)
        && !is_standalone(file, inner.items)
}

fn is_standalone(file: &FileContext<'_>, items: &[NodeId]) -> bool {
    let [item] = items else {
        return false;
    };
    let NodeKind::WithItem(item) = file.ast.kind(*item) else {
        return false;
    };
    matches!(
        file.ast.kind(item.context_expr),
        NodeKind::Expr(Expr::Call { .. })
    ) && seen_name::callee(file, sites::written(file, item.context_expr))
        .is_some_and(|name| STANDALONE.contains(&name.path.as_str()))
}
