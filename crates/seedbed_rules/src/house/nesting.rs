use seedbed_python::{NodeId, NodeKind, Stmt};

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
    let mut waiting = vec![(function, 0)];
    while let Some((parent, depth)) = waiting.pop() {
        for child in file.ast.children(parent) {
            if file.ast.opens_scope(child) {
                continue;
            }
            let level = level_of(file, parent, child, depth);
            if level > depth && level > MAX_DEPTH {
                let message = format!("control flow nested deeper than {MAX_DEPTH} in {name}");
                let subject = file.ast.dotted_name(function).unwrap_or_default();
                found.push_named(file, child, &subject, message);
            }
            waiting.push((child, level));
        }
    }
}

fn level_of(file: &FileContext<'_>, parent: NodeId, child: NodeId, depth: usize) -> usize {
    if is_control(file.ast.kind(child)) && !file.ast.is_sole_orelse_if(parent, child) {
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
