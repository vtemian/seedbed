use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::Semantic;
use crate::binding::BindingKind;
use crate::id::BindingId;
use crate::latest::{Latest, Tree};
use crate::qualified::QualifiedName;
use crate::scope::Place;
use crate::typing::{Reading, Readings};

pub(crate) fn read_extra_items(tree: Tree<'_>, found: &mut Readings<'_>) {
    for class in tree.ast.of_kind(NodeType::ClassDef) {
        if let NodeKind::Stmt(Stmt::ClassDef { keywords, .. }) = tree.ast.kind(class)
            && let Some(items) = extra_items(tree.ast, tree.ast.list(*keywords))
            && is_typed_dict(tree, class)
        {
            found.add(tree, items, Reading::Type);
        }
    }
}

fn extra_items(ast: &Ast, keywords: &[NodeId]) -> Option<NodeId> {
    keywords.iter().find_map(|keyword| {
        let NodeKind::Keyword(keyword) = ast.kind(*keyword) else {
            return None;
        };
        let name = ast.identifier(keyword.arg?);
        (name == "extra_items").then_some(keyword.value)
    })
}

fn is_typed_dict(tree: Tree<'_>, class: NodeId) -> bool {
    let mut seen = HashSet::new();
    let mut waiting = vec![class];
    while let Some(class) = waiting.pop() {
        let NodeKind::Stmt(Stmt::ClassDef { bases, .. }) = tree.ast.kind(class) else {
            continue;
        };
        for base in tree.ast.list(*bases) {
            let base = without_arguments(tree.ast, *base);
            if names_typed_dict(tree, base) {
                return true;
            }
            let Some(binding) = bound(tree, base).filter(|binding| seen.insert(*binding)) else {
                continue;
            };
            if is_functional(tree, binding) {
                return true;
            }
            waiting.extend(class_of(tree.model, binding));
        }
    }
    false
}

fn without_arguments(ast: &Ast, base: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Subscript { value, .. }) = ast.kind(base) {
        return *value;
    }
    base
}

fn names_typed_dict(tree: Tree<'_>, node: NodeId) -> bool {
    tree.name(node).is_some_and(|name| is_member(&name))
}

fn is_member(name: &QualifiedName) -> bool {
    ["typing", "typing_extensions", "_typeshed"]
        .iter()
        .any(|module| name.is(&format!("{module}.TypedDict")))
}

fn bound(tree: Tree<'_>, node: NodeId) -> Option<BindingId> {
    let mut attributes = Vec::new();
    let mut head = node;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = tree.ast.kind(head) {
        attributes.push(tree.ast.identifier(*attr));
        head = *value;
    }
    let Latest::Bound(mut found) = tree.latest(head) else {
        return None;
    };
    for attribute in attributes.iter().rev() {
        let class = class_of(tree.model, found)?;
        found = attribute_of(tree, class, attribute)?;
    }
    Some(found)
}

fn attribute_of(tree: Tree<'_>, class: NodeId, name: &str) -> Option<BindingId> {
    let NodeKind::Stmt(Stmt::ClassDef { body, .. }) = tree.ast.kind(class) else {
        return None;
    };
    let first = tree.ast.list(*body).first()?;
    let scope = tree.model.scope_of(Place::file(*first))?;
    let symbol = tree.model.symbol_named(scope, name)?;
    tree.model.symbol(symbol).bindings.last().copied()
}

fn class_of(model: &Semantic, id: BindingId) -> Option<NodeId> {
    let binding = model.binding(id);
    let is_class = binding.kind == BindingKind::Class && binding.place.quoted.is_none();
    is_class.then_some(binding.place.node)
}

fn is_functional(tree: Tree<'_>, id: BindingId) -> bool {
    let binding = tree.model.binding(id);
    let is_assigned = matches!(
        binding.kind,
        BindingKind::Assignment | BindingKind::AnnotatedAssignment | BindingKind::NamedExpression
    );
    if !is_assigned || binding.place.quoted.is_some() {
        return false;
    }
    let statement = tree.ast.parent(binding.place.node);
    let value = statement.and_then(|statement| assigned_value(tree.ast, statement));
    value.is_some_and(|value| {
        matches!(tree.ast.kind(value), NodeKind::Expr(Expr::Call { func, .. }) if names_typed_dict(tree, *func))
    })
}

fn assigned_value(ast: &Ast, node: NodeId) -> Option<NodeId> {
    if let NodeKind::Stmt(
        Stmt::Assign { value, .. }
        | Stmt::AnnAssign {
            value: Some(value), ..
        },
    )
    | NodeKind::Expr(Expr::NamedExpr { value, .. }) = ast.kind(node)
    {
        return Some(*value);
    }
    None
}
