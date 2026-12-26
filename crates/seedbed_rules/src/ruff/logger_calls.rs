use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_semantic::{Place, QualifiedName};

use crate::ruff::seen_name;
use crate::run::FileContext;

pub(super) fn is_logger_method(name: &str) -> bool {
    matches!(
        name,
        "debug" | "info" | "warn" | "warning" | "error" | "critical" | "log" | "exception"
    )
}

pub(super) fn is_logger_candidate(file: &FileContext<'_>, func: NodeId) -> bool {
    let NodeKind::Expr(Expr::Attribute { value, .. }) = file.ast.kind(func) else {
        return false;
    };
    if let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(*value) {
        return name_of(file, *func)
            .is_some_and(|name| name.is("logging.getLogger") || name.is("logging.Logger"));
    }
    if !has_named_head(file, *value) {
        return false;
    }
    match name_of(file, *value) {
        Some(name) => name.is("logging") || name.is("flask.current_app.logger"),
        None => looks_like_a_logger(file, *value),
    }
}

pub(super) fn name_of(file: &FileContext<'_>, node: NodeId) -> Option<QualifiedName> {
    seen_name::qualified_name(file, Place::file(node))
}

fn has_named_head(file: &FileContext<'_>, node: NodeId) -> bool {
    let mut current = node;
    while let NodeKind::Expr(Expr::Attribute { value, .. }) = file.ast.kind(current) {
        current = *value;
    }
    matches!(file.ast.kind(current), NodeKind::Expr(Expr::Name { .. }))
}

fn looks_like_a_logger(file: &FileContext<'_>, value: NodeId) -> bool {
    let NodeKind::Expr(expression) = file.ast.kind(value) else {
        return false;
    };
    let tail = if let Expr::Attribute { attr, .. } = expression {
        file.ast.identifier(*attr)
    } else if let Expr::Name { id, .. } = expression {
        file.ast.identifier(*id)
    } else {
        return false;
    };
    tail.starts_with("log")
        || tail.starts_with("LOG")
        || ["logger", "logging", "LOGGER", "LOGGING"]
            .iter()
            .any(|end| tail.ends_with(end))
}
