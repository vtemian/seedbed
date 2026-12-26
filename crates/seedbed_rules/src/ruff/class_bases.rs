use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::Ast;
use seedbed_python_semantic::{Binding, BindingKind, Place, Target};

use crate::ruff::seen_name::{self, When};
use crate::run::FileContext;

const ENUMS: [&str; 7] = [
    "enum.Enum",
    "enum.Flag",
    "enum.IntEnum",
    "enum.IntFlag",
    "enum.StrEnum",
    "enum.ReprEnum",
    "enum.CheckEnum",
];

pub(super) fn is_enumeration(file: &FileContext<'_>, class: NodeId, when: When) -> bool {
    any_named_base(file, (class, when), &ENUMS)
}

pub(super) fn any_named_base(
    file: &FileContext<'_>,
    (class, when): (NodeId, When),
    paths: &[&str],
) -> bool {
    any_base(file, (class, when), |base| {
        let base = Place::file(subscripted(file.ast, base));
        seen_name::qualified_name_when(file, base, when)
            .is_some_and(|name| paths.iter().any(|path| name.is(path)))
    })
}

pub(super) fn any_base(
    file: &FileContext<'_>,
    (class, when): (NodeId, When),
    mut holds: impl FnMut(NodeId) -> bool,
) -> bool {
    let mut waiting: Vec<NodeId> = bases(file, class).iter().rev().copied().collect();
    let mut seen = HashSet::new();
    while let Some(base) = waiting.pop() {
        if holds(base) {
            return true;
        }
        if let Some(class) = local_class(file, base, when)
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

pub(super) fn local_class(file: &FileContext<'_>, base: NodeId, when: When) -> Option<NodeId> {
    let base = Place::file(subscripted(file.ast, base));
    class_of(attribute(file, base, when)?)
}

pub(super) fn attribute<'file>(
    file: &FileContext<'file>,
    node: Place,
    when: When,
) -> Option<&'file Binding> {
    attribute_from(file, node, |head, name| {
        seen_name::target_when(file, (head, when), name)
    })
}

pub(super) fn attribute_from<'file>(
    file: &FileContext<'file>,
    node: Place,
    lookup: impl FnOnce(Place, &str) -> Target,
) -> Option<&'file Binding> {
    let ast = file.semantic.tree(file.ast, node);
    let mut attributes = Vec::new();
    let mut head = node;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(head.node) {
        attributes.push(*attr);
        head.node = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(head.node) else {
        return None;
    };
    let Target::Binding(id) = lookup(head, &ast.identifier(*id)) else {
        return None;
    };
    let mut binding = file.semantic.binding(id);
    for attribute in attributes.into_iter().rev() {
        binding = member(file, class_of(binding)?, &ast.identifier(attribute))?;
    }
    Some(binding)
}

pub(super) fn member<'file>(
    file: &FileContext<'file>,
    class: NodeId,
    name: &str,
) -> Option<&'file Binding> {
    let semantic = file.semantic;
    let NodeKind::Stmt(Stmt::ClassDef { body, .. }) = file.ast.kind(class) else {
        return None;
    };
    let first = file.ast.list(*body).first()?;
    let symbol = semantic.symbol_named(semantic.scope_of(Place::file(*first))?, name)?;
    let bindings = semantic.symbol(symbol).bindings.iter();
    let mut found = bindings.map(|id| semantic.binding(*id));
    found
        .clone()
        .rfind(|binding| binding.kind != BindingKind::Declaration)
        .or_else(|| found.next_back())
}

pub(super) fn class_of(binding: &Binding) -> Option<NodeId> {
    let is_class = binding.kind == BindingKind::Class && binding.place.quoted.is_none();
    is_class.then_some(binding.place.node)
}
