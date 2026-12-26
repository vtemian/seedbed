use seedbed_project::PythonVersion;
use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Place, Target};

use super::statements;
use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::seen_name;
use crate::ruff::sites::{self, Site};
use crate::ruff::typed_bindings;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const TRY_EXCEPT_IN_LOOP: Rule = Rule {
    name: "try-except-in-loop",
    summary: "a try inside a loop, which is slow before Python 3.11",
    advice: "move the try around the loop",
    origin: Origin::Ruff("PERF203"),
    exempt_roles: &[],
    check: Check::File(check_try_in_loop),
};

pub(super) const UNNECESSARY_LIST_CAST: Rule = Rule {
    name: "unnecessary-list-cast",
    summary: "an iterable is copied into a list just to loop over it",
    advice: "loop over the iterable itself",
    origin: Origin::Ruff("PERF101"),
    exempt_roles: &[],
    check: Check::File(check_list_cast),
};

const ZERO_COST: PythonVersion = PythonVersion {
    major: 3,
    minor: 11,
};

const MUTATORS: [&str; 8] = [
    "append", "insert", "extend", "remove", "pop", "clear", "reverse", "sort",
];

#[derive(Clone, Copy)]
pub(super) struct Loop<'ast> {
    pub(super) target: NodeId,
    pub(super) iter: NodeId,
    pub(super) body: &'ast [NodeId],
    pub(super) is_async: bool,
}

pub(super) fn for_parts(ast: &Ast, node: NodeId) -> Option<Loop<'_>> {
    let NodeKind::Stmt(
        kind @ (Stmt::For {
            target, iter, body, ..
        }
        | Stmt::AsyncFor {
            target, iter, body, ..
        }),
    ) = ast.kind(node)
    else {
        return None;
    };
    let is_async = matches!(kind, Stmt::AsyncFor { .. });
    Some(Loop {
        target: *target,
        iter: *iter,
        body: ast.list(*body),
        is_async,
    })
}

pub(super) fn loops<'file>(
    file: &FileContext<'file>,
) -> impl Iterator<Item = (Site<'file>, Loop<'file>)> {
    sites::of_kind(file, NodeType::For)
        .chain(sites::of_kind(file, NodeType::AsyncFor))
        .filter_map(|site| for_parts(site.ast, site.node).map(|parts| (site, parts)))
}

fn is_older_target(file: &FileContext<'_>) -> bool {
    file.config.target.is_some_and(|target| target < ZERO_COST)
}

fn check_try_in_loop(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !is_older_target(file) {
        return;
    }
    let whiles = sites::of_kind(file, NodeType::While).filter_map(|site| {
        let NodeKind::Stmt(Stmt::While { body, .. }) = site.ast.kind(site.node) else {
            return None;
        };
        Some((site, site.ast.list(*body)))
    });
    for (site, body) in loops(file)
        .filter(|(_, parts)| !parts.is_async)
        .map(|(site, parts)| (site, parts.body))
        .chain(whiles)
    {
        let ast = site.ast;
        let [only] = body else {
            continue;
        };
        let Some(parts) = statements::try_parts(ast, *only) else {
            continue;
        };
        let Some(handler) = parts.handlers.first() else {
            continue;
        };
        if !leaves_loop(ast, parts.body) {
            let message = "`try`-`except` within a loop incurs performance overhead";
            found.push_range(&file.place, site.range(*handler), message.to_owned());
        }
    }
}

fn leaves_loop(ast: &Ast, body: &[NodeId]) -> bool {
    let mut is_leaving = false;
    statements::walk(ast, body, |node| {
        is_leaving |= matches!(ast.kind(node), NodeKind::Stmt(Stmt::Break | Stmt::Continue));
        !is_leaving && !statements::is_definition(ast.kind(node))
    });
    is_leaving
}

fn check_list_cast(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, parts) in loops(file) {
        let ast = site.ast;
        let Some(call) = call_arguments::call(ast, parts.iter) else {
            continue;
        };
        let [arg] = call.args else {
            continue;
        };
        let end = site.range(site.node).end;
        let is_rebound = matches!(ast.kind(call.func), NodeKind::Expr(Expr::Name { .. }))
            && seen_name::target_after(file, site.place(call.func), end, "list") != Target::Builtin;
        if is_rebound || !statements::is_builtin(file, site, call.func, &["list"]) {
            continue;
        }
        let kind = ast.kind(*arg);
        let is_needless = matches!(
            kind,
            NodeKind::Expr(Expr::Tuple { .. } | Expr::List { .. } | Expr::Set { .. })
        ) || matches!(kind, NodeKind::Expr(Expr::Name { id, .. })
            if holds_collection(file, site.place(*arg), (end, &ast.identifier(*id)))
                && !mutates(ast, parts.body, &ast.identifier(*id)));
        if is_needless {
            let message = "do not cast an iterable to `list` before iterating over it";
            found.push_range(&file.place, site.range(parts.iter), message.to_owned());
        }
    }
}

fn holds_collection(file: &FileContext<'_>, place: Place, (end, name): (usize, &str)) -> bool {
    let Target::Binding(id) = seen_name::target_after(file, place, end, name) else {
        return false;
    };
    typed_bindings::value_of(file, file.semantic.binding(id)).is_some_and(|value| {
        matches!(
            file.ast.kind(value),
            NodeKind::Expr(Expr::Tuple { .. } | Expr::List { .. } | Expr::Set { .. })
        )
    })
}

fn mutates(ast: &Ast, body: &[NodeId], name: &str) -> bool {
    let mut is_mutated = false;
    statements::walk(ast, body, |node| {
        is_mutated |= changes(ast, node, name);
        !is_mutated
    });
    is_mutated
}

fn changes(ast: &Ast, statement: NodeId, name: &str) -> bool {
    let is_name = |node: NodeId| matches!(ast.kind(node), NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == name);
    let is_item = |node: &NodeId| matches!(ast.kind(*node), NodeKind::Expr(Expr::Subscript { value, .. }) if is_name(*value));
    let NodeKind::Stmt(kind) = ast.kind(statement) else {
        return false;
    };
    if let Stmt::Expr { value } = kind {
        return call_arguments::call(ast, *value).is_some_and(|call| {
            let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(call.func) else {
                return false;
            };
            MUTATORS.contains(&&*ast.identifier(*attr)) && is_name(*value)
        });
    }
    if let Stmt::Assign { targets, .. } | Stmt::Delete { targets } = kind {
        return ast.list(*targets).iter().any(is_item);
    }
    if let Stmt::AugAssign { target, .. } = kind {
        return is_name(*target);
    }
    matches!(kind, Stmt::AnnAssign { target, .. } if is_item(target))
}
