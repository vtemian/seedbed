use std::borrow::Cow;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::target_version;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;
pub(super) const EQ_WITHOUT_HASH: Rule = Rule {
    name: "eq-without-hash",
    summary: "a class with __eq__ and no __hash__",
    advice: "define __hash__ with __eq__, or set it to None",
    origin: Origin::Ruff("PLW1641"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if target_version::is_stub(file) {
        return;
    }
    for class in file.ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef { name, body, .. }) = file.ast.kind(class) else {
            continue;
        };
        if defines_only_eq(file.ast, file.ast.list(*body)) {
            let message = "class implements `__eq__` but not `__hash__`".to_owned();
            found.push_range(&file.place, *name, message);
        }
    }
}

fn defines_only_eq(ast: &Ast, body: &[NodeId]) -> bool {
    let mut waiting = body.to_vec();
    let mut has_eq = false;
    while let Some(node) = waiting.pop() {
        if let Some(name) = declared(ast, node) {
            if name == "__hash__" {
                return false;
            }
            has_eq |= name == "__eq__";
        } else if is_compound(ast, node) {
            waiting.extend(
                ast.children(node)
                    .filter(|child| is_block_part(ast, *child)),
            );
        }
    }
    has_eq
}

fn declared(ast: &Ast, node: NodeId) -> Option<Cow<'_, str>> {
    let NodeKind::Stmt(statement) = ast.kind(node) else {
        return None;
    };
    let target = match statement {
        Stmt::FunctionDef { name, .. } | Stmt::AsyncFunctionDef { name, .. } => {
            return Some(ast.identifier(*name));
        }
        Stmt::Assign { targets, .. } => match ast.list(*targets) {
            [only] => *only,
            _ => return None,
        },
        Stmt::AnnAssign { target, .. } => *target,
        Stmt::ClassDef { .. }
        | Stmt::Return { .. }
        | Stmt::Delete { .. }
        | Stmt::TypeAlias { .. }
        | Stmt::AugAssign { .. }
        | Stmt::For { .. }
        | Stmt::AsyncFor { .. }
        | Stmt::While { .. }
        | Stmt::If { .. }
        | Stmt::With { .. }
        | Stmt::AsyncWith { .. }
        | Stmt::Match { .. }
        | Stmt::Raise { .. }
        | Stmt::Try { .. }
        | Stmt::TryStar { .. }
        | Stmt::Assert { .. }
        | Stmt::Import { .. }
        | Stmt::ImportFrom { .. }
        | Stmt::Global { .. }
        | Stmt::Nonlocal { .. }
        | Stmt::Expr { .. }
        | Stmt::Pass
        | Stmt::Break
        | Stmt::Continue => return None,
    };
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(target) else {
        return None;
    };
    Some(ast.identifier(*id))
}

fn is_compound(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Stmt(
            Stmt::With { .. }
                | Stmt::AsyncWith { .. }
                | Stmt::For { .. }
                | Stmt::AsyncFor { .. }
                | Stmt::While { .. }
                | Stmt::If { .. }
                | Stmt::Match { .. }
                | Stmt::Try { .. }
                | Stmt::TryStar { .. }
        ) | NodeKind::ExceptHandler(_)
            | NodeKind::MatchCase(_)
    )
}

fn is_block_part(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Stmt(_) | NodeKind::ExceptHandler(_) | NodeKind::MatchCase(_)
    )
}
