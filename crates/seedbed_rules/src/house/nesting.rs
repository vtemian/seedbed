use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::Ast;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const MAX_DEPTH: usize = 1;

pub(crate) const NESTING: Rule = Rule {
    name: "nesting",
    summary: "control flow nested more than one level inside a function",
    advice: "flatten with early returns, continue or helpers",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for function in file.ast.functions() {
        check_function(file, function, found);
    }
}

fn check_function(file: &FileContext<'_>, function: NodeId, found: &mut Diagnostics) {
    let name = file.ast.function_name(function).unwrap_or_default();
    for node in too_deep(file.ast, function) {
        let message = format!("control flow nested deeper than {MAX_DEPTH} in {name}");
        let subject = file.ast.dotted_name(function).unwrap_or_default();
        found.push_named(file, node, &subject, message);
    }
}

pub(crate) fn too_deep(ast: &Ast, function: NodeId) -> Vec<NodeId> {
    let mut found = Vec::new();
    let mut waiting = vec![(function, 0)];
    while let Some((parent, depth)) = waiting.pop() {
        for child in ast.children(parent) {
            if ast.opens_scope(child) || matches!(ast.kind(child), NodeKind::Expr(_)) {
                continue;
            }
            let level = level_of(ast, parent, child, depth);
            if level > depth && level > MAX_DEPTH {
                found.push(child);
            }
            waiting.push((child, level));
        }
    }
    found
}

fn level_of(ast: &Ast, parent: NodeId, child: NodeId, depth: usize) -> usize {
    if is_control(ast.kind(child)) && !ast.is_sole_orelse_if(parent, child) {
        return depth + 1;
    }
    depth
}

fn is_control(kind: &NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Stmt(
            Stmt::If { .. }
                | Stmt::For { .. }
                | Stmt::AsyncFor { .. }
                | Stmt::While { .. }
                | Stmt::Try { .. }
                | Stmt::TryStar { .. }
                | Stmt::With { .. }
                | Stmt::AsyncWith { .. }
                | Stmt::Match { .. }
        )
    )
}
