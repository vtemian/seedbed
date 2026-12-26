use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Place, ScopeKind};

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

type Path = Vec<(usize, usize)>;

pub(super) const REDECLARED_ASSIGNED_NAME: Rule = Rule {
    name: "redeclared-assigned-name",
    summary: "a name assigned twice by one assignment",
    advice: "keep one of the targets, or name the other",
    origin: Origin::Ruff("PLW0128"),
    exempt_roles: &[],
    check: Check::File(redeclared),
};

pub(super) const SELF_ASSIGNING_VARIABLE: Rule = Rule {
    name: "self-assigning-variable",
    summary: "a variable assigned to itself",
    advice: "delete the assignment",
    origin: Origin::Ruff("PLW0127"),
    exempt_roles: &[],
    check: Check::File(self_assigned),
};

fn redeclared(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for statement in ast.of_kind(NodeType::Assign) {
        let NodeKind::Stmt(Stmt::Assign { targets, .. }) = ast.kind(statement) else {
            continue;
        };
        let targets = ast.list(*targets);
        if let [only] = targets
            && sequence(ast, *only).is_none()
        {
            continue;
        }
        let mut seen = HashSet::new();
        let mut waiting: Vec<NodeId> = targets.iter().rev().copied().collect();
        while let Some(node) = waiting.pop() {
            if let Some(items) = sequence(ast, node) {
                waiting.extend(items.iter().rev());
            } else if let NodeKind::Expr(Expr::Starred { value, .. }) = ast.kind(node) {
                waiting.push(*value);
            } else if let Some(name) = written_name(ast, node)
                && !binding_facts::is_dummy(&name)
                && !seen.insert(name.clone())
            {
                let message = format!("redeclared variable `{name}` in assignment");
                found.push(file, node, message);
            }
        }
    }
}

fn written_name(ast: &Ast, node: NodeId) -> Option<Cow<'_, str>> {
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) else {
        return None;
    };
    Some(ast.identifier(*id))
}

fn sequence(ast: &Ast, node: NodeId) -> Option<&[NodeId]> {
    let NodeKind::Expr(Expr::Tuple { elts, .. } | Expr::List { elts, .. }) = ast.kind(node) else {
        return None;
    };
    Some(ast.list(*elts))
}

fn self_assigned(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for statement in ast.of_kinds(&[NodeType::Assign, NodeType::AnnAssign]) {
        let values = assigned(ast, statement);
        if values.len() < 2 || are_distinct_names(ast, &values) || in_class(file, statement) {
            continue;
        }
        compare(file, &values, found);
    }
}

fn assigned(ast: &Ast, statement: NodeId) -> Vec<NodeId> {
    if let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = ast.kind(statement)
        && (targets.len > 1 || may_match(ast, *value))
    {
        let targets = ast.list(*targets).iter().chain([value]);
        return targets
            .copied()
            .filter(|node| may_match(ast, *node))
            .collect();
    }
    if let NodeKind::Stmt(Stmt::AnnAssign {
        target,
        value: Some(value),
        ..
    }) = ast.kind(statement)
        && may_match(ast, *value)
    {
        return [*target, *value]
            .into_iter()
            .filter(|node| may_match(ast, *node))
            .collect();
    }
    Vec::new()
}

fn may_match(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Name { .. } | Expr::Tuple { .. })
    )
}

fn are_distinct_names(ast: &Ast, values: &[NodeId]) -> bool {
    let [left, right] = values else {
        return false;
    };
    let names = (written_name(ast, *left), written_name(ast, *right));
    matches!(names, (Some(left), Some(right)) if left != right)
}

fn in_class(file: &FileContext<'_>, statement: NodeId) -> bool {
    let scope = file.semantic.scope_of(Place::file(statement));
    scope.is_some_and(|scope| file.semantic.scope(scope).kind == ScopeKind::Class)
}

fn compare(file: &FileContext<'_>, values: &[NodeId], found: &mut Diagnostics) {
    let mut later: HashMap<(Path, String), usize> = HashMap::new();
    for value in values.iter().rev() {
        let leaves = leaves(file.ast, *value);
        for (key, node) in &leaves {
            for _ in 0..later.get(key).copied().unwrap_or_default() {
                let message = format!("self-assignment of variable `{}`", key.1);
                found.push(file, *node, message);
            }
        }
        for (key, _) in leaves {
            *later.entry(key).or_default() += 1;
        }
    }
}

fn leaves(ast: &Ast, value: NodeId) -> Vec<((Path, String), NodeId)> {
    let mut leaves = Vec::new();
    let mut waiting = vec![(Path::new(), value)];
    while let Some((path, node)) = waiting.pop() {
        if let Some(name) = written_name(ast, node) {
            leaves.push(((path, name.into_owned()), node));
        } else if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(node) {
            let items = ast.list(*elts);
            for (index, item) in items.iter().enumerate() {
                let mut inner = path.clone();
                inner.push((items.len(), index));
                waiting.push((inner, *item));
            }
        }
    }
    leaves
}
