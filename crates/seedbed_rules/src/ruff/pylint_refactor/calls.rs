use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::called_names;
use crate::ruff::pylint_refactor::names;
use crate::ruff::trees;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MANUAL_FROM_IMPORT: Rule = Rule {
    name: "manual-from-import",
    summary: "import a.b as b",
    advice: "write from a import b",
    origin: Origin::Ruff("PLR0402"),
    exempt_roles: &[],
    check: Check::File(check_manual_from_import),
};

pub(super) const SYS_EXIT_ALIAS: Rule = Rule {
    name: "sys-exit-alias",
    summary: "the exit or quit helper of the site module",
    advice: "call sys.exit",
    origin: Origin::Ruff("PLR1722"),
    exempt_roles: &[],
    check: Check::File(check_sys_exit_alias),
};

fn check_manual_from_import(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::Alias) {
        check_alias(file, node, found);
    }
}

fn check_alias(file: &FileContext<'_>, node: NodeId, found: &mut Diagnostics) {
    let ast = file.ast;
    let NodeKind::Alias(alias) = ast.kind(node) else {
        return;
    };
    let Some(asname) = alias.asname else {
        return;
    };
    let written: String = ast
        .identifier(alias.name)
        .chars()
        .filter(|character| !character.is_whitespace() && *character != '\\')
        .collect();
    let Some((module, name)) = written.rsplit_once('.') else {
        return;
    };
    let is_import = ast
        .parent(node)
        .is_some_and(|parent| matches!(ast.kind(parent), NodeKind::Stmt(Stmt::Import { .. })));
    if is_import && name == ast.identifier(asname) {
        let message = format!("write `from {module} import {name}` in place of the alias");
        found.push(file, node, message);
    }
}

fn check_sys_exit_alias(file: &FileContext<'_>, found: &mut Diagnostics) {
    let imports = names::Imports::of(file);
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kind(NodeType::Call) {
            let NodeKind::Expr(Expr::Call { func, .. }) = tree.ast.kind(node) else {
                continue;
            };
            if !imports.may_be_builtin(tree.ast, *func, &["exit", "quit"]) {
                continue;
            }
            let Some(name) = called_names::builtin(file, tree.place(*func)) else {
                continue;
            };
            if name == "exit" || name == "quit" {
                let message = format!("use `sys.exit` instead of `{name}`");
                found.push_range(&file.place, tree.range(*func), message);
            }
        }
    }
}
