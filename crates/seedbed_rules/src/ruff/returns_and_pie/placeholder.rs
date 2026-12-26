use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, BlockName, Constant, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::if_chain;
use crate::ruff::returns_and_pie::function;
use crate::ruff::seen_name;
use crate::ruff::type_checking;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const PROTOCOLS: &[&str] = &["typing.Protocol", "typing_extensions.Protocol"];

const ABSTRACT: &[&str] = &[
    "abc.abstractmethod",
    "abc.abstractclassmethod",
    "abc.abstractstaticmethod",
    "abc.abstractproperty",
];

pub(super) const UNNECESSARY_PLACEHOLDER: Rule = Rule {
    name: "unnecessary-placeholder",
    summary: "a pass or ... that does nothing",
    advice: "remove the placeholder statement",
    origin: Origin::Ruff("PIE790"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for node in ast.of_kinds(&[NodeType::Pass, NodeType::Expr]) {
        let is_pass = matches!(ast.kind(node), NodeKind::Stmt(Stmt::Pass));
        if !is_pass && !is_ellipsis(ast, node) {
            continue;
        }
        let Some(position) = function::position(ast, node) else {
            continue;
        };
        if position.statements.len() < 2 {
            continue;
        }
        let is_silenced = if is_pass {
            position.statements[..position.index]
                .iter()
                .any(|before| is_ellipsis(ast, *before))
                && keeps_ellipsis(file, node)
        } else {
            keeps_ellipsis(file, node)
        };
        if is_silenced {
            continue;
        }
        let text = if is_pass { "pass" } else { "..." };
        let message = format!("unnecessary {text} statement");
        found.push_range(&file.place, ast.range(node), message);
    }
}

fn is_ellipsis(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Stmt(Stmt::Expr { value })
            if matches!(ast.constant(*value), Some(Constant::Ellipsis))
    )
}

fn keeps_ellipsis(file: &FileContext<'_>, node: NodeId) -> bool {
    let ast = file.ast;
    let mut child = node;
    while let Some(parent) = function::parent_statement(ast, child) {
        if is_keeper(file, parent, child) {
            return true;
        }
        child = parent;
    }
    false
}

fn is_keeper(file: &FileContext<'_>, parent: NodeId, child: NodeId) -> bool {
    let ast = file.ast;
    let kind = ast.kind(parent);
    if let NodeKind::Stmt(Stmt::ClassDef { bases, .. }) = kind {
        return ast.list(*bases).iter().any(|base| is_protocol(file, *base));
    }
    if let NodeKind::Stmt(
        Stmt::FunctionDef { decorator_list, .. } | Stmt::AsyncFunctionDef { decorator_list, .. },
    ) = kind
    {
        return ast
            .list(*decorator_list)
            .iter()
            .any(|decorator| seen_name::is_any(file, Place::file(*decorator), ABSTRACT));
    }
    let NodeKind::Stmt(Stmt::If { test, .. }) = kind else {
        return false;
    };
    !if_chain::is_elif(ast, parent)
        && type_checking::is_test(file, *test)
        && function::position(ast, child).is_some_and(|position| position.name == BlockName::Body)
}

fn is_protocol(file: &FileContext<'_>, base: NodeId) -> bool {
    let class = if let NodeKind::Expr(Expr::Subscript { value, .. }) = file.ast.kind(base) {
        *value
    } else {
        base
    };
    seen_name::is_any(file, Place::file(class), PROTOCOLS)
}
