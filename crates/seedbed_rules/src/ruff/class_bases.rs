use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::Ast;
use seedbed_python_semantic::{BindingId, BindingKind, Place, Resolution};

use crate::run::FileContext;

#[derive(Clone, Copy)]
pub(super) enum Lookup {
    AsWritten,
    FromModule,
}

pub(super) fn any_base(
    file: &FileContext<'_>,
    class: NodeId,
    lookup: Lookup,
    mut holds: impl FnMut(NodeId) -> bool,
) -> bool {
    let mut waiting: Vec<NodeId> = bases(file, class).iter().rev().copied().collect();
    let mut seen = HashSet::new();
    while let Some(base) = waiting.pop() {
        if holds(base) {
            return true;
        }
        if let Some(class) = local_class(file, base, lookup)
            && seen.insert(class.0)
        {
            waiting.extend(bases(file, class).iter().rev());
        }
    }
    false
}

fn bases<'file>(file: &FileContext<'file>, class: NodeId) -> &'file [NodeId] {
    if let NodeKind::Stmt(Stmt::ClassDef { bases, .. }) = file.ast.kind(class) {
        return file.ast.list(*bases);
    }
    &[]
}

pub(super) fn subscripted(ast: &Ast, node: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Subscript { value, .. }) = ast.kind(node) {
        return *value;
    }
    node
}

pub(super) fn local_class(file: &FileContext<'_>, base: NodeId, lookup: Lookup) -> Option<NodeId> {
    let mut node = subscripted(file.ast, base);
    let mut attributes = Vec::new();
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = file.ast.kind(node) {
        attributes.push(*attr);
        node = *value;
    }
    let mut found = head_binding(file, node, lookup);
    while let Some(attribute) = attributes.pop() {
        let class = class_of(file, found?)?;
        let NodeKind::Stmt(Stmt::ClassDef { body, .. }) = file.ast.kind(class) else {
            return None;
        };
        let first = *file.ast.list(*body).first()?;
        let scope = file.semantic.scope_of(Place::file(first))?;
        let name = file.ast.identifier(attribute);
        let symbol = file.semantic.symbol_named(scope, &name)?;
        found = file.semantic.symbol(symbol).bindings.last().copied();
    }
    class_of(file, found?)
}

fn head_binding(file: &FileContext<'_>, head: NodeId, lookup: Lookup) -> Option<BindingId> {
    let semantic = file.semantic;
    match lookup {
        Lookup::FromModule => {
            let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(head) else {
                return None;
            };
            let name = file.ast.identifier(*id);
            let symbol = semantic.symbol_named(semantic.module_scope(), &name)?;
            semantic.symbol(symbol).bindings.last().copied()
        }
        Lookup::AsWritten => {
            let reference = semantic.reference_at(Place::file(head))?;
            let Resolution::Symbol(symbol) = semantic.reference(reference).resolution else {
                return None;
            };
            let start = file.ast.range(head).start;
            let mut bindings = semantic.symbol(symbol).bindings.iter().rev();
            bindings
                .find(|binding| semantic.binding(**binding).range.start < start)
                .copied()
        }
    }
}

fn class_of(file: &FileContext<'_>, binding: BindingId) -> Option<NodeId> {
    let binding = file.semantic.binding(binding);
    (binding.kind == BindingKind::Class).then_some(binding.place.node)
}
