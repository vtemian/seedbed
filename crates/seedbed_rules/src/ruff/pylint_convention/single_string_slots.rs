use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const SINGLE_STRING_SLOTS: Rule = Rule {
    name: "single-string-slots",
    summary: "__slots__ assigned a string",
    advice: "assign a tuple of names",
    origin: Origin::Ruff("PLC0205"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for class in file.ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef { body, .. }) = file.ast.kind(class) else {
            continue;
        };
        for statement in file.ast.list(*body) {
            for _ in 0..strings_assigned(file.ast, *statement) {
                let message = "class __slots__ should be a non-string iterable".to_owned();
                found.push(file, *statement, message);
            }
        }
    }
}

fn strings_assigned(ast: &Ast, statement: NodeId) -> usize {
    let kind = ast.kind(statement);
    if let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = kind
        && is_string(ast, *value)
    {
        let targets = ast.list(*targets).iter();
        return targets.filter(|target| is_slots(ast, **target)).count();
    }
    if let NodeKind::Stmt(Stmt::AnnAssign {
        target,
        value: Some(value),
        ..
    }) = kind
    {
        return usize::from(is_slots(ast, *target) && is_string(ast, *value));
    }
    0
}

fn is_slots(ast: &Ast, target: NodeId) -> bool {
    matches!(ast.kind(target), NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == "__slots__")
}

fn is_string(ast: &Ast, value: NodeId) -> bool {
    let kind = ast.kind(value);
    if let NodeKind::Expr(Expr::Constant { value, .. }) = kind {
        return matches!(value.kind, LiteralKind::Str);
    }
    matches!(kind, NodeKind::Expr(Expr::JoinedStr { .. }))
}
