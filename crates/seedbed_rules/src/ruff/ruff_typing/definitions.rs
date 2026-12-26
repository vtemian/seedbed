use seedbed_python::{Arguments, Expr, NodeId, NodeKind};
use seedbed_python_ast::{Field, NodeType};
use seedbed_python_semantic::{Place, ScopeKind};

use crate::diagnostic::Diagnostics;
use crate::ruff::seen_name;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const POST_INIT: Rule = Rule {
    name: "post-init-default",
    summary: "a __post_init__ parameter with a default in a dataclass",
    advice: "declare a field with InitVar instead",
    origin: Origin::Ruff("RUF033"),
    exempt_roles: &[],
    check: Check::File(check_post_init),
};

const ATTRS: &[&str] = &[
    "attr.define",
    "attr.frozen",
    "attr.mutable",
    "attr.s",
    "attr.attributes",
    "attr.attrs",
    "attrs.define",
    "attrs.frozen",
    "attrs.mutable",
];

fn check_post_init(file: &FileContext<'_>, found: &mut Diagnostics) {
    let kinds = [NodeType::FunctionDef, NodeType::AsyncFunctionDef];
    for function in file.ast.of_kinds(&kinds) {
        if file.ast.function_name(function).as_deref() != Some("__post_init__")
            || !is_in_dataclass(file, function)
        {
            continue;
        }
        for default in defaults(file, function) {
            found.push(
                file,
                default,
                "`__post_init__` method with argument defaults".to_owned(),
            );
        }
    }
}

fn is_in_dataclass(file: &FileContext<'_>, function: NodeId) -> bool {
    let scope = file.semantic.scope_of(Place::file(function));
    let Some(scope) = scope.map(|scope| file.semantic.scope(scope)) else {
        return false;
    };
    scope.kind == ScopeKind::Class && is_dataclass(file, (scope.place.node, function))
}

fn is_dataclass(file: &FileContext<'_>, (class, function): (NodeId, NodeId)) -> bool {
    let ast = file.ast;
    let mut decorators = ast
        .children(class)
        .filter(|child| ast.field(*child) == Some(Field::DecoratorList));
    decorators
        .find_map(|decorator| {
            let func = if let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(decorator) {
                *func
            } else {
                decorator
            };
            let name = seen_name::qualified_name_from(
                file,
                Place::file(func),
                Some(Place::file(function)),
            )?;
            if name.is("dataclasses.dataclass") {
                return Some(true);
            }
            ATTRS.iter().any(|path| name.is(path)).then_some(false)
        })
        .unwrap_or(false)
}

fn defaults(file: &FileContext<'_>, function: NodeId) -> Vec<NodeId> {
    let ast = file.ast;
    let arguments = ast.children(function).find_map(|child| {
        let NodeKind::Arguments(arguments) = ast.kind(child) else {
            return None;
        };
        Some(arguments)
    });
    let Some(Arguments {
        defaults,
        kw_defaults,
        ..
    }) = arguments
    else {
        return Vec::new();
    };
    let positional = ast.list(*defaults).iter().copied();
    let named = ast.optional_list(*kw_defaults).iter().flatten().copied();
    positional.chain(named).collect()
}
