use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Field, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const BREAK_OUTSIDE_LOOP: Rule = Rule {
    name: "break-outside-loop",
    summary: "a break outside a loop",
    advice: "move the break into a loop or remove it",
    origin: Origin::Ruff("F701"),
    exempt_roles: &[],
    check: Check::File(check_break_outside_loop),
};

pub(super) const CONTINUE_OUTSIDE_LOOP: Rule = Rule {
    name: "continue-outside-loop",
    summary: "a continue outside a loop",
    advice: "move the continue into a loop or remove it",
    origin: Origin::Ruff("F702"),
    exempt_roles: &[],
    check: Check::File(check_continue_outside_loop),
};

fn check_break_outside_loop(file: &FileContext<'_>, found: &mut Diagnostics) {
    outside_loop(file, NodeType::Break, "`break` outside loop", found);
}

fn check_continue_outside_loop(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "`continue` not properly in loop";
    outside_loop(file, NodeType::Continue, message, found);
}

fn outside_loop(file: &FileContext<'_>, kind: NodeType, message: &str, found: &mut Diagnostics) {
    for node in file.ast.of_kind(kind) {
        if !is_in_loop(file.ast, node) {
            found.push(file, node, message.to_owned());
        }
    }
}

fn is_in_loop(ast: &Ast, node: NodeId) -> bool {
    let mut child = node;
    while let Some(parent) = ast.parent(child) {
        let kind = ast.kind(parent);
        if matches!(
            kind,
            NodeKind::Stmt(Stmt::For { .. } | Stmt::AsyncFor { .. } | Stmt::While { .. })
        ) && ast.field(child) != Some(Field::Orelse)
        {
            return true;
        }
        if matches!(
            kind,
            NodeKind::Stmt(
                Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. } | Stmt::ClassDef { .. }
            )
        ) {
            return false;
        }
        child = parent;
    }
    false
}
