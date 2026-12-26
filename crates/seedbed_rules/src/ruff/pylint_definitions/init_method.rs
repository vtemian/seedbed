use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Constant, NodeType};
use seedbed_python_semantic::{Place, ScopeKind};

use crate::diagnostic::Diagnostics;
use crate::ruff::seen_name;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const NOT_INSTANCE_DECORATORS: [&str; 6] = [
    ".staticmethod",
    "builtins.staticmethod",
    "abc.abstractstaticmethod",
    ".classmethod",
    "builtins.classmethod",
    "abc.abstractclassmethod",
];

pub(super) const RETURN_IN_INIT: Rule = Rule {
    name: "return-in-init",
    summary: "__init__ returns a value",
    advice: "remove the value, __init__ can only return None",
    origin: Origin::Ruff("PLE0101"),
    exempt_roles: &[],
    check: Check::File(check_return),
};

pub(super) const YIELD_IN_INIT: Rule = Rule {
    name: "yield-in-init",
    summary: "__init__ is a generator",
    advice: "move the generator into another method",
    origin: Origin::Ruff("PLE0100"),
    exempt_roles: &[],
    check: Check::File(check_yield),
};

fn check_return(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::Return) {
        let NodeKind::Stmt(Stmt::Return { value: Some(value) }) = file.ast.kind(node) else {
            continue;
        };
        if !matches!(file.ast.constant(*value), Some(Constant::None)) && is_in_init(file, node) {
            found.push(file, node, "explicit return in __init__".to_owned());
        }
    }
}

fn check_yield(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kinds(&[NodeType::Yield, NodeType::YieldFrom]) {
        if is_in_init(file, node) {
            found.push(file, node, "__init__ method is a generator".to_owned());
        }
    }
}

fn is_in_init(file: &FileContext<'_>, node: NodeId) -> bool {
    let Some(id) = file.semantic.scope_of(Place::file(node)) else {
        return false;
    };
    let scope = file.semantic.scope(id);
    if scope.kind != ScopeKind::Function
        || file.ast.function_name(scope.place.node).as_deref() != Some("__init__")
    {
        return false;
    }
    let mut parent = scope.parent;
    while let Some(id) = parent {
        let outer = file.semantic.scope(id);
        if outer.kind != ScopeKind::TypeParameters {
            return outer.kind == ScopeKind::Class && !is_decorated(file, scope.place.node);
        }
        parent = outer.parent;
    }
    false
}

fn is_decorated(file: &FileContext<'_>, function: NodeId) -> bool {
    let NodeKind::Stmt(
        Stmt::FunctionDef { decorator_list, .. } | Stmt::AsyncFunctionDef { decorator_list, .. },
    ) = file.ast.kind(function)
    else {
        return false;
    };
    file.ast.list(*decorator_list).iter().any(|decorator| {
        let mut called = *decorator;
        if let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(called) {
            called = *func;
        }
        seen_name::is_any(file, Place::file(called), &NOT_INSTANCE_DECORATORS)
    })
}
