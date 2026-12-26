use seedbed_python::{NodeId, NodeKind, Stmt, TextRange};

use super::shared;
use crate::diagnostic::Diagnostics;
use crate::ruff::class_bases;
use crate::ruff::decorators;
use crate::ruff::seen_name::When;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const NOT_INSTANCE_DECORATORS: &[&str] = &[
    ".staticmethod",
    "builtins.staticmethod",
    "abc.abstractstaticmethod",
    ".classmethod",
    "builtins.classmethod",
    "abc.abstractclassmethod",
];

pub(super) const CACHED_INSTANCE_METHOD: Rule = Rule {
    name: "cached-instance-method",
    summary: "a function cache on a method, which keeps every instance alive",
    advice: "cache a module-level function, or use cached_property",
    origin: Origin::Ruff("B019"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for function in file.ast.functions() {
        let NodeKind::Stmt(
            Stmt::FunctionDef {
                name,
                decorator_list,
                ..
            }
            | Stmt::AsyncFunctionDef {
                name,
                decorator_list,
                ..
            },
        ) = file.ast.kind(function)
        else {
            continue;
        };
        let decorators = file.ast.list(*decorator_list);
        let Some(class) = owning_class(file, function).filter(|_| !decorators.is_empty()) else {
            continue;
        };
        let caches: Vec<NodeId> = decorators
            .iter()
            .copied()
            .filter(|node| is_cache(file, *node))
            .collect();
        if caches.is_empty()
            || !is_instance_method(file, *name, decorators)
            || class_bases::is_enumeration(file, class, When::After(function))
        {
            continue;
        }
        for decorator in caches {
            let message = "use of `functools.lru_cache` or `functools.cache` on methods can lead \
                           to memory leaks";
            found.push_range(
                &file.place,
                decorators::with_at(file, decorator),
                message.to_owned(),
            );
        }
    }
}

fn owning_class(file: &FileContext<'_>, function: NodeId) -> Option<NodeId> {
    let class = file.ast.enclosing_class(function)?;
    let is_nearest = file
        .ast
        .enclosing_function(function)
        .is_none_or(|outer| file.ast.position(outer) < file.ast.position(class));
    is_nearest.then_some(class)
}

fn callable(file: &FileContext<'_>, decorator: NodeId) -> NodeId {
    shared::call_parts(file.ast, decorator).map_or(decorator, |(func, _, _)| func)
}

fn is_cache(file: &FileContext<'_>, decorator: NodeId) -> bool {
    let called = callable(file, decorator);
    shared::is_named(file, called, "functools.lru_cache")
        || shared::is_named(file, called, "functools.cache")
}

fn is_instance_method(file: &FileContext<'_>, name: TextRange, decorators: &[NodeId]) -> bool {
    let name = file.ast.identifier(name);
    !matches!(
        &*name,
        "__new__" | "__init_subclass__" | "__class_getitem__"
    ) && !decorators.iter().any(|decorator| {
        let called = callable(file, *decorator);
        NOT_INSTANCE_DECORATORS
            .iter()
            .any(|path| shared::is_named(file, called, path))
    })
}
