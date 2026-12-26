use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_semantic::{Place, ScopeKind};

use crate::ruff::call_arguments;
use crate::ruff::star_builtins;
use crate::run::FileContext;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum MethodKind {
    Static,
    Class,
    New,
    Instance,
}

pub(super) fn method_kind(file: &FileContext<'_>, function: NodeId) -> Option<MethodKind> {
    if parent_scope(file, function) != Some(ScopeKind::Class) {
        return None;
    }
    if is_marked(
        file,
        function,
        &["builtins.staticmethod", "abc.abstractstaticmethod"],
    ) {
        return Some(MethodKind::Static);
    }
    if is_marked(
        file,
        function,
        &["builtins.classmethod", "abc.abstractclassmethod"],
    ) {
        return Some(MethodKind::Class);
    }
    Some(match file.ast.function_name(function).as_deref() {
        Some("__new__") => MethodKind::New,
        Some("__init_subclass__" | "__class_getitem__") => MethodKind::Class,
        _ => MethodKind::Instance,
    })
}

pub(super) fn parent_scope(file: &FileContext<'_>, function: NodeId) -> Option<ScopeKind> {
    let mut next = file.semantic.scope_of(Place::file(function));
    while let Some(id) = next {
        let scope = file.semantic.scope(id);
        if scope.kind != ScopeKind::TypeParameters {
            return Some(scope.kind);
        }
        next = scope.parent;
    }
    None
}

pub(super) fn is_marked(file: &FileContext<'_>, function: NodeId, paths: &[&str]) -> bool {
    let NodeKind::Stmt(
        Stmt::FunctionDef { decorator_list, .. } | Stmt::AsyncFunctionDef { decorator_list, .. },
    ) = file.ast.kind(function)
    else {
        return false;
    };
    file.ast.list(*decorator_list).iter().any(|decorator| {
        let callable =
            call_arguments::call(file.ast, *decorator).map_or(*decorator, |call| call.func);
        let name = star_builtins::qualified_name(file, callable).or_else(|| {
            file.semantic
                .qualified_names(file.ast, Place::file(callable))
                .pop()
        });
        name.is_some_and(|name| paths.iter().any(|path| name.is(path)))
    })
}
