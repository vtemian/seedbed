use std::collections::HashMap;

use seedbed_python::{Arguments, Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant, Field, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::measures;
use crate::ruff::called_names;
use crate::ruff::pylint_refactor::names;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const PROPERTY_WITH_PARAMETERS: Rule = Rule {
    name: "property-with-parameters",
    summary: "a property that takes parameters",
    advice: "take no parameters or write a method",
    origin: Origin::Ruff("PLR0206"),
    exempt_roles: &[],
    check: Check::File(check_property_with_parameters),
};

pub(super) const STOP_ITERATION_RETURN: Rule = Rule {
    name: "stop-iteration-return",
    summary: "StopIteration raised inside a generator",
    advice: "return instead",
    origin: Origin::Ruff("PLR1708"),
    exempt_roles: &[],
    check: Check::File(check_stop_iteration_return),
};

pub(super) const USELESS_RETURN: Rule = Rule {
    name: "useless-return",
    summary: "a bare return that ends a function",
    advice: "delete the return",
    origin: Origin::Ruff("PLR1711"),
    exempt_roles: &[],
    check: Check::File(check_useless_return),
};

const PROPERTIES: &[&str] = &[
    "builtins.property",
    "enum.property",
    "functools.cached_property",
    "abc.abstractproperty",
    "types.DynamicClassAttribute",
];

fn check_property_with_parameters(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in names::functions(file.ast) {
        let NodeKind::Stmt(
            Stmt::FunctionDef {
                name,
                args,
                decorator_list,
                ..
            }
            | Stmt::AsyncFunctionDef {
                name,
                args,
                decorator_list,
                ..
            },
        ) = file.ast.kind(node)
        else {
            continue;
        };
        if decorator_list.len == 0 || parameters(file.ast, *args) <= 1 {
            continue;
        }
        let is_property = file.ast.list(*decorator_list).iter().any(|decorator| {
            let callable = names::callable(file.ast, *decorator);
            matches!(
                file.ast.kind(callable),
                NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
            ) && called_names::path(file, Place::file(callable))
                .is_some_and(|name| PROPERTIES.contains(&name.as_str()))
        });
        if is_property {
            let message = "a property cannot take parameters".to_owned();
            found.push_range(&file.place, *name, message);
        }
    }
}

fn parameters(ast: &Ast, arguments: NodeId) -> u32 {
    let NodeKind::Arguments(Arguments {
        posonlyargs,
        args,
        vararg,
        kwonlyargs,
        kwarg,
        ..
    }) = ast.kind(arguments)
    else {
        return 0;
    };
    posonlyargs.len
        + args.len
        + kwonlyargs.len
        + u32::from(vararg.is_some())
        + u32::from(kwarg.is_some())
}

fn check_stop_iteration_return(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut generators = HashMap::new();
    let imports = names::Imports::of(file);
    for node in file.ast.of_kind(NodeType::Raise) {
        let NodeKind::Stmt(Stmt::Raise { exc: Some(exc), .. }) = file.ast.kind(node) else {
            continue;
        };
        let raised = names::callable(file.ast, *exc);
        if !imports.may_be_builtin(file.ast, raised, &["StopIteration"])
            || called_names::builtin(file, Place::file(raised)).as_deref() != Some("StopIteration")
        {
            continue;
        }
        let Some(function) = function_around(file.ast, node) else {
            continue;
        };
        let is_generator = generators
            .entry(function.0)
            .or_insert_with(|| yields(file.ast, function));
        if *is_generator {
            let message = "raise of `StopIteration` in a generator, return instead".to_owned();
            found.push(file, node, message);
        }
    }
}

fn function_around(ast: &Ast, node: NodeId) -> Option<NodeId> {
    let mut child = node;
    while let Some(parent) = ast.parent(child) {
        let is_function = matches!(
            ast.kind(parent),
            NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. })
        );
        if is_function {
            return (ast.field(child) == Some(Field::Body)).then_some(parent);
        }
        child = parent;
    }
    None
}

fn yields(ast: &Ast, function: NodeId) -> bool {
    let mut waiting: Vec<NodeId> = ast
        .children(function)
        .filter(|child| ast.field(*child) == Some(Field::Body))
        .collect();
    while let Some(node) = waiting.pop() {
        let kind = ast.kind(node);
        if matches!(
            kind,
            NodeKind::Expr(Expr::Yield { .. } | Expr::YieldFrom { .. })
        ) {
            return true;
        }
        let is_apart = matches!(
            kind,
            NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. })
                | NodeKind::Expr(Expr::Lambda { .. })
        );
        if !is_apart {
            waiting.extend(ast.children(node));
        }
    }
    false
}

fn check_useless_return(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for node in names::functions(ast) {
        let Some(last) = bare_return_at_end(ast, node) else {
            continue;
        };
        if measures::returns(ast, node).len() <= 1 {
            found.push(
                file,
                last,
                "useless `return` at the end of the function".to_owned(),
            );
        }
    }
}

fn bare_return_at_end(ast: &Ast, node: NodeId) -> Option<NodeId> {
    let NodeKind::Stmt(
        Stmt::FunctionDef { body, returns, .. } | Stmt::AsyncFunctionDef { body, returns, .. },
    ) = ast.kind(node)
    else {
        return None;
    };
    let is_none = |value: NodeId| matches!(ast.constant(value), Some(Constant::None));
    if returns.is_some_and(|returns| !is_none(returns)) {
        return None;
    }
    let body = ast.list(*body);
    let [first, .., last] = body else {
        return None;
    };
    let NodeKind::Stmt(Stmt::Return { value }) = ast.kind(*last) else {
        return None;
    };
    if value.is_some_and(|value| !is_none(value)) || body.len() == 2 && is_text(ast, *first) {
        return None;
    }
    Some(*last)
}

fn is_text(ast: &Ast, statement: NodeId) -> bool {
    let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(statement) else {
        return false;
    };
    matches!(ast.constant(*value), Some(Constant::Text(_)))
}
