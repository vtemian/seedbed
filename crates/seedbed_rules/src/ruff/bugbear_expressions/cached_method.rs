use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_semantic::{BindingKind, Place};

use super::shared;
use crate::diagnostic::Diagnostics;
use crate::ruff::comprehensions::shared::shadowing_binding;
use crate::ruff::decorators;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const ENUMS: &[&str] = &[
    "enum.Enum",
    "enum.Flag",
    "enum.IntEnum",
    "enum.IntFlag",
    "enum.StrEnum",
    "enum.ReprEnum",
    "enum.CheckEnum",
];

const NOT_INSTANCE_DECORATORS: &[&str] = &[
    "builtins.staticmethod",
    "abc.abstractstaticmethod",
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
            || is_enumeration(file, function, class)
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

fn is_enumeration(file: &FileContext<'_>, function: NodeId, class: NodeId) -> bool {
    let mut seen = HashSet::new();
    let mut waiting = vec![class];
    while let Some(class) = waiting.pop() {
        let NodeKind::Stmt(Stmt::ClassDef { bases, .. }) = file.ast.kind(class) else {
            continue;
        };
        for base in file.ast.list(*bases) {
            let base = if let NodeKind::Expr(Expr::Subscript { value, .. }) = file.ast.kind(*base) {
                *value
            } else {
                *base
            };
            if ENUMS.iter().any(|path| shared::is_named(file, base, path)) {
                return true;
            }
            if let Some(local) = local_class(file, function, base)
                && seen.insert(local.0)
            {
                waiting.push(local);
            }
        }
    }
    false
}

fn local_class(file: &FileContext<'_>, function: NodeId, base: NodeId) -> Option<NodeId> {
    let mut attributes = Vec::new();
    let mut node = base;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = file.ast.kind(node) {
        attributes.push(*attr);
        node = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(node) else {
        return None;
    };
    let binding = shadowing_binding(file, Place::file(function), &file.ast.identifier(*id))
        .filter(|binding| binding.kind == BindingKind::Class && binding.place.quoted.is_none())?;
    let mut class = binding.place.node;
    for attribute in attributes.into_iter().rev() {
        class = inner_class(file, class, &file.ast.identifier(attribute))?;
    }
    Some(class)
}

fn inner_class(file: &FileContext<'_>, class: NodeId, wanted: &str) -> Option<NodeId> {
    let NodeKind::Stmt(Stmt::ClassDef { body, .. }) = file.ast.kind(class) else {
        return None;
    };
    file.ast.list(*body).iter().copied().find(|node| {
        matches!(
            file.ast.kind(*node),
            NodeKind::Stmt(Stmt::ClassDef { name, .. }) if file.ast.identifier(*name) == wanted
        )
    })
}
