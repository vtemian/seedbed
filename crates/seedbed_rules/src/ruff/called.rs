use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_semantic::{BindingKind, Place, Resolution, Root};

use crate::run::FileContext;

pub(super) fn path(file: &FileContext<'_>, call: NodeId) -> Option<String> {
    let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(call) else {
        return None;
    };
    let name = file.semantic.callee(file.ast, call)?;
    match name.root {
        Root::Absolute => Some(name.path.clone()),
        Root::Local => is_defined(file, *func).then(|| {
            file.module
                .map(|module| format!("{}.{}", module.name, name.path))
        })?,
        Root::Relative(level) => file.module?.resolve(level, Some(&name.path)),
    }
}

pub(super) fn is(file: &FileContext<'_>, call: NodeId, wanted: &str) -> bool {
    path(file, call).is_some_and(|path| path == wanted)
}

fn is_defined(file: &FileContext<'_>, mut func: NodeId) -> bool {
    while let NodeKind::Expr(Expr::Attribute { value, .. }) = file.ast.kind(func) {
        func = *value;
    }
    let semantic = file.semantic;
    let Some(reference) = semantic.reference_at(Place::file(func)) else {
        return false;
    };
    let Resolution::Symbol(symbol) = semantic.reference(reference).resolution else {
        return false;
    };
    let bindings = semantic.symbol(symbol).bindings.iter();
    bindings
        .map(|id| semantic.binding(*id))
        .max_by_key(|binding| binding.range.start)
        .is_some_and(|binding| matches!(binding.kind, BindingKind::Function | BindingKind::Class))
}
