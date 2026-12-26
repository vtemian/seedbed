use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Field, NodeType};
use seedbed_python_semantic::{BindingKind, Place, Target};

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::logger_calls;
use crate::ruff::seen_name;
use crate::ruff::sites;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ERROR_INSTEAD_OF_EXCEPTION: Rule = Rule {
    name: "error-instead-of-exception",
    summary: "logging.error in an exception handler",
    advice: "use logging.exception to keep the traceback",
    origin: Origin::Ruff("TRY400"),
    exempt_roles: &[],
    check: Check::File(check_error),
};

pub(super) const VERBOSE_LOG_MESSAGE: Rule = Rule {
    name: "verbose-log-message",
    summary: "the exception object is passed to logging.exception",
    advice: "drop it, the traceback already has it",
    origin: Origin::Ruff("TRY401"),
    exempt_roles: &[],
    check: Check::File(check_verbose),
};

fn check_error(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (node, call) in calls_in_handlers(file, "error") {
        if !logs_traceback(file, call) {
            let message = "use `logging.exception` instead of `logging.error`";
            found.push_range(&file.place, file.ast.range(node), message.to_owned());
        }
    }
}

fn check_verbose(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "redundant exception object included in `logging.exception` call";
    for (_, call) in calls_in_handlers(file, "exception") {
        let mut waiting = call.args.to_vec();
        while let Some(node) = waiting.pop() {
            let kind = file.ast.kind(node);
            if matches!(kind, NodeKind::Expr(Expr::Name { .. })) && is_caught(file, node) {
                found.push_range(&file.place, file.ast.range(node), message.to_owned());
            } else if !matches!(kind, NodeKind::Expr(Expr::Attribute { .. })) {
                waiting.extend(file.ast.children(node));
            }
        }
    }
}

fn is_in_later_body(ast: &Ast, name: NodeId) -> bool {
    let mut child = name;
    while let Some(parent) = ast.parent(child) {
        let kind = ast.kind(parent);
        if matches!(kind, NodeKind::ExceptHandler(_)) {
            return false;
        }
        let is_function = matches!(
            kind,
            NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. })
                | NodeKind::Expr(Expr::Lambda { .. })
        );
        if is_function && ast.field(child) == Some(Field::Body) {
            return true;
        }
        child = parent;
    }
    false
}

fn is_caught(file: &FileContext<'_>, name: NodeId) -> bool {
    if is_in_later_body(file.ast, name) {
        return false;
    }
    let Some(reference) = file.semantic.reference_at(Place::file(name)) else {
        return false;
    };
    let Target::Binding(binding) = binding_facts::linear(file).target(reference) else {
        return false;
    };
    file.semantic.binding(binding).kind == BindingKind::ExceptHandler
}

fn calls_in_handlers<'file>(
    file: &FileContext<'file>,
    level: &'static str,
) -> impl Iterator<Item = (NodeId, Call<'file>)> {
    let ast: &'file Ast = file.ast;
    ast.of_kind(NodeType::Call).filter_map(move |node| {
        let call = call_arguments::call(ast, node)?;
        let is_logged = logs_at(file, (node, call), level) && is_in_handler(ast, node);
        is_logged.then_some((node, call))
    })
}

fn is_in_handler(ast: &Ast, node: NodeId) -> bool {
    let mut child = node;
    while let Some(parent) = ast.parent(child) {
        if let NodeKind::ExceptHandler(handler) = ast.kind(parent) {
            let seedbed_python::ExceptHandler::ExceptHandler { type_, .. } = handler;
            return type_.is_none_or(|caught| caught.0 != child.0);
        }
        child = parent;
    }
    false
}

fn logs_at(file: &FileContext<'_>, (node, call): (NodeId, Call<'_>), level: &str) -> bool {
    let kind = file.ast.kind(call.func);
    if let NodeKind::Expr(Expr::Attribute { attr, .. }) = kind {
        return file.ast.identifier(*attr) == level
            && logger_calls::is_logger_candidate(file, call.func);
    }
    matches!(kind, NodeKind::Expr(Expr::Name { .. }))
        && seen_name::callee(file, sites::written(file, node))
            .is_some_and(|name| is_logging(&name.path, level))
}

fn is_logging(path: &str, level: &str) -> bool {
    path.strip_prefix("logging.") == Some(level)
}

fn logs_traceback(file: &FileContext<'_>, call: Call<'_>) -> bool {
    let Some((_, value)) = call.keyword("exc_info") else {
        return false;
    };
    let ast = file.ast;
    if let NodeKind::Expr(Expr::Constant { value, .. }) = ast.kind(value) {
        return matches!(value.kind, LiteralKind::True);
    }
    call_arguments::call(ast, value).is_some_and(|call| {
        logger_calls::name_of(file, call.func).is_some_and(|name| name.is("sys.exc_info"))
    })
}
