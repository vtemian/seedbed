use std::borrow::Cow;
use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Annotation, Ast, Constant, Field};

pub(crate) fn last_name(ast: &Ast, node: NodeId) -> Option<Cow<'_, str>> {
    let kind = ast.kind(node);
    if let NodeKind::Expr(Expr::Name { id: name, .. } | Expr::Attribute { attr: name, .. }) = kind {
        return Some(ast.identifier(*name));
    }
    None
}

pub(crate) fn parameters(ast: &Ast, function: NodeId) -> impl Iterator<Item = NodeId> + '_ {
    ast.children(function)
        .filter(|child| ast.field(*child) == Some(Field::Args))
        .flat_map(|arguments| ast.children(arguments))
        .filter(|child| matches!(ast.kind(*child), NodeKind::Arg(_)))
}

pub(crate) fn child_in(ast: &Ast, parent: NodeId, field: Field) -> Option<NodeId> {
    ast.children(parent)
        .find(|child| ast.field(*child) == Some(field))
}

pub(crate) fn text_holds(ast: &Ast, node: NodeId, parts: &[&str]) -> bool {
    matches!(
        ast.constant(node),
        Some(Constant::Text(text)) if parts.iter().any(|part| text.contains(part))
    )
}

pub(crate) fn type_positions<F: Fn(NodeId) -> bool>(ast: &Ast, opens: F) -> HashSet<u32> {
    let mut found = HashSet::new();
    for node in ast.nodes() {
        if is_value(ast, node) {
            continue;
        }
        let inherited = ast
            .parent(node)
            .is_some_and(|parent| found.contains(&parent.0));
        if inherited || opens(node) {
            found.insert(node.0);
        }
    }
    found
}

pub(crate) fn walk_quoted<F: FnMut(&Ast, NodeId)>(first: Annotation, parts: &[&str], mut visit: F) {
    let mut waiting = vec![first];
    while let Some(annotation) = waiting.pop() {
        let ast = annotation.ast();
        let root = ast.root();
        let types = type_positions(ast, |node| node.0 == root.0);
        for node in ast.nodes() {
            visit(ast, node);
            if types.contains(&node.0) && text_holds(ast, node, parts) {
                waiting.extend(ast.quoted_annotation(node));
            }
        }
    }
}

fn is_value(ast: &Ast, node: NodeId) -> bool {
    let Some(parent) = ast.parent(node) else {
        return false;
    };
    if ast.field(node) == Some(Field::Slice) {
        return is_subscript_of(ast, parent, "Literal");
    }
    let is_slice_tuple = ast.field(parent) == Some(Field::Slice)
        && ast
            .parent(parent)
            .is_some_and(|outer| is_subscript_of(ast, outer, "Annotated"));
    is_slice_tuple
        && ast
            .children(parent)
            .next()
            .is_some_and(|first| first.0 != node.0)
}

fn is_subscript_of(ast: &Ast, node: NodeId, name: &str) -> bool {
    let NodeKind::Expr(Expr::Subscript { value, .. }) = ast.kind(node) else {
        return false;
    };
    last_name(ast, *value).is_some_and(|found| found == name)
}

pub(crate) fn declared_annotation(ast: &Ast, bound: NodeId) -> Option<NodeId> {
    if matches!(ast.kind(bound), NodeKind::Arg(_)) {
        return child_in(ast, bound, Field::Annotation);
    }
    let statement = binding_statement(ast, bound)?;
    let NodeKind::Stmt(Stmt::AnnAssign { annotation, .. }) = ast.kind(statement) else {
        return None;
    };
    Some(*annotation)
}

pub(crate) fn assigned_value(ast: &Ast, bound: NodeId) -> Option<NodeId> {
    let statement = binding_statement(ast, bound)?;
    let kind = ast.kind(statement);
    if let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = kind {
        let is_target = ast.list(*targets).iter().any(|target| target.0 == bound.0);
        return is_target.then_some(*value);
    }
    child_in(ast, statement, Field::Value)
        .filter(|_| matches!(kind, NodeKind::Stmt(Stmt::AnnAssign { .. })))
}

fn binding_statement(ast: &Ast, bound: NodeId) -> Option<NodeId> {
    if matches!(ast.kind(bound), NodeKind::Stmt(_)) {
        return Some(bound);
    }
    ast.parent(bound)
}
