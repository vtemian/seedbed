use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::returns_and_pie::function::{self, Surveys};
use crate::ruff::seen_name;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const PROPERTIES: &[&str] = &[
    ".property",
    "builtins.property",
    "enum.property",
    "functools.cached_property",
    "abc.abstractproperty",
    "types.DynamicClassAttribute",
];

pub(super) const UNNECESSARY_RETURN_NONE: Rule = Rule {
    name: "unnecessary-return-none",
    summary: "return None in a function with no other result",
    advice: "write a bare return",
    origin: Origin::Ruff("RET501"),
    exempt_roles: &[],
    check: Check::File(check_none),
};

pub(super) const IMPLICIT_RETURN_VALUE: Rule = Rule {
    name: "implicit-return-value",
    summary: "a bare return in a function that returns values",
    advice: "write return None",
    origin: Origin::Ruff("RET502"),
    exempt_roles: &[],
    check: Check::File(check_bare),
};

fn check_none(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    let mut surveys = Surveys::default();
    for node in ast.of_kind(NodeType::Return) {
        let Some(value) = value_of(ast, node) else {
            continue;
        };
        if !function::is_none(ast, value) {
            continue;
        }
        let Some(owner) = ast.enclosing_function(node) else {
            continue;
        };
        let has_result = surveys.of(ast, owner).is_none_or(|facts| facts.has_result);
        if has_result || !allows_bare_return(file, owner) {
            continue;
        }
        let message = "return None in a function that returns nothing else".to_owned();
        found.push_range(&file.place, ast.range(node), message);
    }
}

fn check_bare(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    let mut surveys = Surveys::default();
    for node in ast.of_kind(NodeType::Return) {
        if value_of(ast, node).is_some() {
            continue;
        }
        let Some(owner) = ast.enclosing_function(node) else {
            continue;
        };
        if surveys.of(ast, owner).is_some_and(|facts| facts.has_result) {
            let message = "bare return in a function that returns a value".to_owned();
            found.push_range(&file.place, ast.range(node), message);
        }
    }
}

fn value_of(ast: &Ast, node: NodeId) -> Option<NodeId> {
    let NodeKind::Stmt(Stmt::Return { value }) = ast.kind(node) else {
        return None;
    };
    *value
}

fn allows_bare_return(file: &FileContext<'_>, function: NodeId) -> bool {
    let ast = file.ast;
    let NodeKind::Stmt(
        Stmt::FunctionDef {
            decorator_list,
            returns,
            ..
        }
        | Stmt::AsyncFunctionDef {
            decorator_list,
            returns,
            ..
        },
    ) = ast.kind(function)
    else {
        return false;
    };
    returns.is_none_or(|returns| function::is_none(ast, returns))
        && !ast
            .list(*decorator_list)
            .iter()
            .any(|decorator| is_property(file, *decorator))
}

fn is_property(file: &FileContext<'_>, decorator: NodeId) -> bool {
    let callable = if let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(decorator) {
        *func
    } else {
        decorator
    };
    seen_name::is_any(file, Place::file(callable), PROPERTIES)
}
