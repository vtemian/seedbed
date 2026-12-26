use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_semantic::{BindingKind, Place, QualifiedName, Resolution, Root};

use crate::ruff::{reached_binding, target_version};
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
    let Some(head) = head_of(file, *value) else {
        return false;
    };
    match name_of(file, *value) {
        Some(name) if name.root == Root::Absolute => {
            name.is("logging") || name.is("flask.current_app.logger")
        }
        Some(name) if is_imported_relatively(file, &name) => false,
        Some(_) | None => !is_definition(file, head) && looks_like_a_logger(file, *value),
    }
}

pub(super) fn name_of(file: &FileContext<'_>, node: NodeId) -> Option<QualifiedName> {
    if head_of(file, node).is_some_and(|head| is_declaration_in_stub(file, head)) {
        return None;
    }
    file.semantic
        .qualified_names(file.ast, Place::file(node))
        .pop()
}

fn is_declaration_in_stub(file: &FileContext<'_>, head: NodeId) -> bool {
    target_version::is_stub(file)
        && reached_binding::resolve(file, Place::file(head))
            .is_some_and(|found| file.semantic.binding(found.id).kind == BindingKind::Declaration)
}

fn is_imported_relatively(file: &FileContext<'_>, name: &QualifiedName) -> bool {
    let Root::Relative(level) = name.root else {
        return false;
    };
    file.module
        .is_some_and(|module| module.is_in_package && module.resolve(level, None).is_some())
}

fn head_of(file: &FileContext<'_>, node: NodeId) -> Option<NodeId> {
    let mut current = node;
    while let NodeKind::Expr(Expr::Attribute { value, .. }) = file.ast.kind(current) {
        current = *value;
    }
    matches!(file.ast.kind(current), NodeKind::Expr(Expr::Name { .. })).then_some(current)
}

fn is_definition(file: &FileContext<'_>, head: NodeId) -> bool {
    let semantic = file.semantic;
    let Some(reference) = semantic.reference_at(Place::file(head)) else {
        return false;
    };
    let Resolution::Symbol(symbol) = semantic.reference(reference).resolution else {
        return false;
    };
    let last = semantic.symbol(symbol).bindings.last();
    last.is_some_and(|binding| {
        matches!(
            semantic.binding(*binding).kind,
            BindingKind::Function | BindingKind::Class
        )
    })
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
