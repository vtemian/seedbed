use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, Operator, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::pylint_calls::async_context;
use crate::ruff::sites::{self, Site};
use crate::ruff::{call_arguments, constant_values};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const DUPLICATE_ENTRY_IN_DUNDER_ALL: Rule = Rule {
    name: "duplicate-entry-in-dunder-all",
    summary: "a name listed twice in __all__",
    advice: "remove the duplicate entry",
    origin: Origin::Ruff("RUF068"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let assignments = [NodeType::Assign, NodeType::AugAssign, NodeType::AnnAssign];
    for statement in file.ast.of_kinds(&assignments) {
        let Some((target, value)) = written(file.ast, statement) else {
            continue;
        };
        let site = sites::written(file, statement);
        check_value(file, site, (target, value), found);
    }
    for site in sites::of_kind(file, NodeType::Call) {
        if let Some(pair) = extended(site.ast, site.node) {
            check_value(file, site, pair, found);
        }
    }
}

fn written(ast: &Ast, statement: NodeId) -> Option<(NodeId, NodeId)> {
    let NodeKind::Stmt(statement) = ast.kind(statement) else {
        return None;
    };
    if let Stmt::Assign { targets, value, .. } = statement {
        return match ast.list(*targets) {
            [target] => Some((*target, *value)),
            _ => None,
        };
    }
    if let Stmt::AugAssign { target, op, value } = statement {
        return matches!(op, Operator::Add).then_some((*target, *value));
    }
    if let Stmt::AnnAssign { target, value, .. } = statement {
        return Some((*target, (*value)?));
    }
    None
}

fn extended(ast: &Ast, node: NodeId) -> Option<(NodeId, NodeId)> {
    let call = call_arguments::call(ast, node)?;
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(call.func) else {
        return None;
    };
    if !call.keywords.is_empty() || ast.identifier(*attr) != "extend" {
        return None;
    }
    let [passed] = call.args else {
        return None;
    };
    Some((*value, *passed))
}

fn check_value(
    file: &FileContext<'_>,
    site: Site<'_>,
    (target, value): (NodeId, NodeId),
    found: &mut Diagnostics,
) {
    let ast = site.ast;
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(target) else {
        return;
    };
    if ast.identifier(*id) != "__all__" {
        return;
    }
    if async_context::written_in(file, site.place(target)) != Some(file.semantic.module_scope()) {
        return;
    }
    let NodeKind::Expr(Expr::List { elts, .. } | Expr::Tuple { elts, .. }) = ast.kind(value) else {
        return;
    };
    let mut seen = HashSet::new();
    for element in ast.list(*elts) {
        let Some(name) = constant_values::text(ast, *element) else {
            continue;
        };
        if !seen.insert(name) {
            let message = "`__all__` contains duplicate entries".to_owned();
            found.push_range(&file.place, site.range(*element), message);
        }
    }
}
