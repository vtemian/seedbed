use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, NodeList, Stmt};
use seedbed_python_ast::{Ast, Constant, NodeType};

use super::names_builtin;
use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const DUPLICATE_BASES: Rule = Rule {
    name: "duplicate-bases",
    summary: "a class that lists the same base twice",
    advice: "remove the repeated base",
    origin: Origin::Ruff("PLE0241"),
    exempt_roles: &[],
    check: Check::File(check_bases),
};

pub(super) const NON_SLOT_ASSIGNMENT: Rule = Rule {
    name: "non-slot-assignment",
    summary: "an attribute assigned in __init__ that __slots__ does not declare",
    advice: "add the attribute to __slots__",
    origin: Origin::Ruff("PLE0237"),
    exempt_roles: &[],
    check: Check::File(check_slots),
};

fn check_bases(file: &FileContext<'_>, found: &mut Diagnostics) {
    for class in file.ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef { name, bases, .. }) = file.ast.kind(class) else {
            continue;
        };
        if bases.len < 2 {
            continue;
        }
        let mut seen = HashSet::new();
        for base in file.ast.list(*bases) {
            let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(*base) else {
                continue;
            };
            let written = file.ast.identifier(*id);
            if !seen.insert(written.clone()) {
                let class_name = file.ast.identifier(*name);
                let message = format!("duplicate base {written} for class {class_name}");
                found.push(file, *base, message);
            }
        }
    }
}

fn check_slots(file: &FileContext<'_>, found: &mut Diagnostics) {
    for class in file.ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef { bases, body, .. }) = file.ast.kind(class) else {
            continue;
        };
        let Some(mut slots) = declared_slots(file.ast, *body) else {
            continue;
        };
        if slots.is_empty()
            || slots.contains("__dict__")
            || !file
                .ast
                .list(*bases)
                .iter()
                .all(|base| names_builtin(file, *base, "object"))
        {
            continue;
        }
        add_setters(file.ast, *body, &mut slots);
        for statement in initializers(file.ast, *body) {
            check_assignment(file, statement, &slots, found);
        }
    }
}

fn declared_slots(ast: &Ast, body: NodeList) -> Option<HashSet<String>> {
    let mut slots = HashSet::new();
    for statement in ast.list(body) {
        let NodeKind::Stmt(statement) = ast.kind(*statement) else {
            continue;
        };
        if let Some((target, value)) = written_slots(ast, statement)
            && is_name(ast, target, "__slots__")
        {
            add_slots(ast, value, &mut slots)?;
        }
    }
    Some(slots)
}

fn written_slots(ast: &Ast, statement: &Stmt) -> Option<(NodeId, NodeId)> {
    if let Stmt::Assign { targets, value, .. } = statement {
        return (targets.len == 1).then(|| (ast.list(*targets)[0], *value));
    }
    if let Stmt::AnnAssign {
        target,
        value: Some(value),
        ..
    }
    | Stmt::AugAssign { target, value, .. } = statement
    {
        return Some((*target, *value));
    }
    None
}

fn add_slots(ast: &Ast, value: NodeId, slots: &mut HashSet<String>) -> Option<()> {
    if let NodeKind::Expr(Expr::Tuple { elts, .. } | Expr::List { elts, .. } | Expr::Set { elts }) =
        ast.kind(value)
    {
        for element in ast.list(*elts) {
            slots.insert(text(ast, *element)?);
        }
    }
    if let NodeKind::Expr(Expr::Dict { keys, .. }) = ast.kind(value) {
        for key in ast.optional_list(*keys) {
            slots.insert(text(ast, (*key)?)?);
        }
    }
    Some(())
}

fn text(ast: &Ast, node: NodeId) -> Option<String> {
    if let Some(Constant::Text(value)) = ast.constant(node) {
        return Some(value.into_owned());
    }
    None
}

fn add_setters(ast: &Ast, body: NodeList, slots: &mut HashSet<String>) {
    for statement in ast.list(body) {
        let NodeKind::Stmt(
            Stmt::FunctionDef { decorator_list, .. }
            | Stmt::AsyncFunctionDef { decorator_list, .. },
        ) = ast.kind(*statement)
        else {
            continue;
        };
        for decorator in ast.list(*decorator_list) {
            let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(*decorator) else {
                continue;
            };
            let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*value) else {
                continue;
            };
            if ast.identifier(*attr) == "setter" {
                slots.insert(ast.identifier(*id).into_owned());
            }
        }
    }
}

fn initializers(ast: &Ast, body: NodeList) -> impl Iterator<Item = NodeId> + '_ {
    ast.list(body)
        .iter()
        .filter(|statement| ast.function_name(**statement).as_deref() == Some("__init__"))
        .flat_map(|function| body_of(ast, *function))
        .copied()
}

fn body_of(ast: &Ast, function: NodeId) -> &[NodeId] {
    if let NodeKind::Stmt(Stmt::FunctionDef { body, .. } | Stmt::AsyncFunctionDef { body, .. }) =
        ast.kind(function)
    {
        return ast.list(*body);
    }
    &[]
}

fn check_assignment(
    file: &FileContext<'_>,
    statement: NodeId,
    slots: &HashSet<String>,
    found: &mut Diagnostics,
) {
    let Some(target) = assigned_target(file.ast, statement) else {
        return;
    };
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = file.ast.kind(target) else {
        return;
    };
    let attribute = file.ast.identifier(*attr);
    if is_name(file.ast, *value, "self") && !slots.contains(attribute.as_ref()) {
        let message = format!("attribute {attribute} is not defined in the class's __slots__");
        found.push(file, target, message);
    }
}

fn assigned_target(ast: &Ast, statement: NodeId) -> Option<NodeId> {
    if let NodeKind::Stmt(Stmt::Assign { targets, .. }) = ast.kind(statement) {
        return (targets.len == 1).then(|| ast.list(*targets)[0]);
    }
    if let NodeKind::Stmt(Stmt::AnnAssign { target, .. } | Stmt::AugAssign { target, .. }) =
        ast.kind(statement)
    {
        return Some(*target);
    }
    None
}

fn is_name(ast: &Ast, node: NodeId, name: &str) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == name)
}
