use std::borrow::Cow;
use std::collections::HashSet;

use seedbed_project::Role;
use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::house::raw_text::{Tainted, is_raw, last_part};
use crate::house::reporting::{on_one_line, report, repr};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const LOGGERS: [&str; 3] = ["log", "logger", "logging"];
const LEVELS: [&str; 9] = [
    "debug",
    "info",
    "warning",
    "warn",
    "error",
    "critical",
    "fatal",
    "log",
    "exception",
];
const READ: [NodeType; 5] = [
    NodeType::Assign,
    NodeType::AnnAssign,
    NodeType::AugAssign,
    NodeType::NamedExpr,
    NodeType::Call,
];
const TRACEBACK: &str = "a logged traceback prints the exception message raw";

pub(crate) const LOG_ARGUMENTS: Rule = Rule {
    name: "log-arguments",
    summary: "raw external text or a traceback handed to a logger",
    advice: "pass external text through excerpt, and log ids, codes and counts as arguments",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Script, Role::Migration],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut calls = file.ast.of_kind(NodeType::Call);
    if !calls.any(|call| logger_method(file, call).is_some()) {
        return;
    }
    let scopes = file.ast.of_kinds(&[
        NodeType::FunctionDef,
        NodeType::AsyncFunctionDef,
        NodeType::Lambda,
    ]);
    for scope in std::iter::once(file.ast.root()).chain(scopes) {
        check_scope(file, scope, found);
    }
}

fn is_scope(file: &FileContext<'_>, node: NodeId) -> bool {
    matches!(
        file.ast.kind(node),
        NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. })
            | NodeKind::Expr(Expr::Lambda { .. })
    )
}

fn check_scope(file: &FileContext<'_>, scope: NodeId, found: &mut Diagnostics) {
    let mut tainted = Tainted::new();
    for node in own_nodes(file, scope) {
        track(file, node, &mut tainted);
        check_call(file, node, &tainted, found);
    }
}

fn own_nodes(file: &FileContext<'_>, scope: NodeId) -> Vec<NodeId> {
    let mut waiting: Vec<NodeId> = file.ast.children(scope).collect();
    let mut own = Vec::new();
    while let Some(node) = waiting.pop() {
        if READ.contains(&NodeType::of(file.ast.kind(node))) {
            own.push(node);
        }
        if !is_scope(file, node) {
            waiting.extend(file.ast.children(node));
        }
    }
    own.sort_by_key(|node| (file.ast.range(*node).start, file.ast.position(*node)));
    own
}

fn track<'run>(file: &FileContext<'run>, node: NodeId, tainted: &mut Tainted<'run>) {
    let (targets, value, keeps): (&[NodeId], NodeId, bool) = match file.ast.kind(node) {
        NodeKind::Stmt(Stmt::Assign { targets, value, .. }) => {
            (file.ast.list(*targets), *value, false)
        }
        NodeKind::Stmt(Stmt::AnnAssign {
            target,
            value: Some(value),
            ..
        }) => (std::slice::from_ref(target), *value, false),
        NodeKind::Stmt(Stmt::AugAssign { target, value, .. }) => {
            (std::slice::from_ref(target), *value, true)
        }
        NodeKind::Expr(Expr::NamedExpr { target, value }) => {
            (std::slice::from_ref(target), *value, false)
        }
        NodeKind::Mod(_)
        | NodeKind::Stmt(_)
        | NodeKind::Expr(_)
        | NodeKind::ExceptHandler(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_)
        | NodeKind::Comprehension(_)
        | NodeKind::Arguments(_)
        | NodeKind::Arg(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::MatchCase(_) => return,
    };
    let raw = is_raw(file, value, tainted);
    let (names, items) = stored(file, targets);
    if raw {
        tainted.extend(names);
        tainted.extend(items);
    } else if !keeps {
        for name in names {
            tainted.remove(&name);
        }
    }
}

fn stored<'run>(
    file: &FileContext<'run>,
    targets: &[NodeId],
) -> (HashSet<Cow<'run, str>>, HashSet<Cow<'run, str>>) {
    let mut names = HashSet::new();
    let mut items = HashSet::new();
    let mut waiting: Vec<(NodeId, bool)> = targets.iter().map(|target| (*target, false)).collect();
    while let Some((node, item)) = waiting.pop() {
        match file.ast.kind(node) {
            NodeKind::Expr(Expr::Name { id, ctx }) => {
                let found = if item { &mut items } else { &mut names };
                if item || matches!(ctx, ExprContext::Store) {
                    found.insert(file.ast.identifier(*id));
                }
            }
            NodeKind::Expr(Expr::Subscript { value, .. }) => waiting.push((*value, true)),
            NodeKind::Expr(Expr::Tuple { .. } | Expr::List { .. } | Expr::Starred { .. }) => {
                waiting.extend(file.ast.children(node).map(|child| (child, item)));
            }
            NodeKind::Mod(_)
            | NodeKind::Stmt(_)
            | NodeKind::Expr(_)
            | NodeKind::ExceptHandler(_)
            | NodeKind::Pattern(_)
            | NodeKind::TypeIgnore(_)
            | NodeKind::TypeParam(_)
            | NodeKind::Comprehension(_)
            | NodeKind::Arguments(_)
            | NodeKind::Arg(_)
            | NodeKind::Keyword(_)
            | NodeKind::Alias(_)
            | NodeKind::WithItem(_)
            | NodeKind::MatchCase(_) => {}
        }
    }
    (names, items)
}

fn check_call(
    file: &FileContext<'_>,
    node: NodeId,
    tainted: &Tainted<'_>,
    found: &mut Diagnostics,
) {
    let NodeKind::Expr(Expr::Call { args, keywords, .. }) = file.ast.kind(node) else {
        return;
    };
    let Some(method) = logger_method(file, node) else {
        return;
    };
    let mut values = file.ast.list(*args).to_vec();
    let mut kept = method == "exception";
    for child in file.ast.list(*keywords) {
        let NodeKind::Keyword(keyword) = file.ast.kind(*child) else {
            continue;
        };
        if keyword
            .arg
            .is_some_and(|arg| file.ast.identifier(arg) == "exc_info")
        {
            kept = kept || !is_off(file, keyword.value);
        } else {
            values.push(keyword.value);
        }
    }
    for value in values {
        if is_raw(file, value, tainted) {
            let shown = repr(&on_one_line(file.ast, value));
            let message = format!("log argument {shown} is raw external text");
            report(found, file, node, message);
        }
    }
    if kept {
        report(found, file, node, TRACEBACK.to_owned());
    }
}

fn logger_method<'run>(file: &FileContext<'run>, call: NodeId) -> Option<Cow<'run, str>> {
    let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(call) else {
        return None;
    };
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = file.ast.kind(*func) else {
        return None;
    };
    let method = file.ast.identifier(*attr);
    (LEVELS.contains(&method.as_ref()) && is_logger(&last_part(file, *value))).then_some(method)
}

fn is_logger(receiver: &str) -> bool {
    let receiver = receiver.to_lowercase();
    LOGGERS.contains(&receiver.as_str())
        || receiver.ends_with("_log")
        || receiver.ends_with("_logger")
}

fn is_off(file: &FileContext<'_>, value: NodeId) -> bool {
    matches!(
        file.ast.constant(value),
        Some(Constant::Bool(false) | Constant::None)
    )
}
