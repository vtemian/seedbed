use std::borrow::Cow;
use std::collections::HashMap;

use seedbed_python::{Expr, NodeKind};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{BindingKind, Place, QualifiedName, Root, Target};

use crate::ruff::sites::Site;
use crate::ruff::{binding_facts, call_arguments};
use crate::run::FileContext;

pub(super) fn target(file: &FileContext<'_>, place: Place, name: &str) -> Target {
    binding_facts::linear(file).named((file.semantic, file.ast), place, name)
}

pub(super) fn target_after(file: &FileContext<'_>, place: Place, end: usize, name: &str) -> Target {
    binding_facts::linear(file).named_after((file.semantic, file.ast), (place, end), name)
}

pub(super) fn reached(file: &FileContext<'_>, name: Place, from: Place) -> Option<Target> {
    let ast = file.semantic.tree(file.ast, name);
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(name.node) else {
        return None;
    };
    let linear = binding_facts::linear(file);
    let is_resolved = |target: &Target| {
        matches!(
            target,
            Target::Binding(_) | Target::Builtin | Target::Implicit
        )
    };
    let resolved = file
        .semantic
        .reference_at(name)
        .filter(|read| match file.semantic.reference_at(from) {
            Some(now) => *read == now || linear.is_read_before(*read, now),
            None => linear
                .deferral(*read)
                .is_none_or(|later| holds(file, later, from)),
        })
        .map(|read| linear.target(read));
    match resolved {
        Some(Target::Starred) => None,
        Some(target) if is_resolved(&target) => Some(target),
        Some(_) | None => Some(target(file, from, &ast.identifier(*id))),
    }
}

fn holds(file: &FileContext<'_>, outer: Place, inner: Place) -> bool {
    let (outer_range, inner_range) = (
        file.semantic.range(file.ast, outer),
        file.semantic.range(file.ast, inner),
    );
    outer_range.start <= inner_range.start && inner_range.end <= outer_range.end
}

pub(super) fn calls(file: &FileContext<'_>, site: Site<'_>, path: &str) -> bool {
    callee(file, site).is_some_and(|name| name.is(path))
}

pub(super) fn callee<'found>(
    file: &'found FileContext<'_>,
    site: Site<'_>,
) -> Option<Cow<'found, QualifiedName>> {
    if site.quoted.is_some() {
        let call = call_arguments::call(site.ast, site.node)?;
        return qualified_name(file, site.place(call.func)).map(Cow::Owned);
    }
    let callees = file.shared.callees.get_or_init(|| callees(file));
    callees.get(&site.node.0).map(Cow::Borrowed)
}

fn callees(file: &FileContext<'_>) -> HashMap<u32, QualifiedName> {
    let calls = file.ast.of_kind(NodeType::Call);
    let named = calls.filter_map(|node| {
        let call = call_arguments::call(file.ast, node)?;
        Some((node.0, qualified_name(file, Place::file(call.func))?))
    });
    named.collect()
}

pub(super) fn qualified_name(file: &FileContext<'_>, place: Place) -> Option<QualifiedName> {
    qualified_name_from(file, place, None)
}

pub(super) fn qualified_name_from(
    file: &FileContext<'_>,
    place: Place,
    from: Option<Place>,
) -> Option<QualifiedName> {
    let ast = file.semantic.tree(file.ast, place);
    let mut attributes = Vec::new();
    let mut head = place;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(head.node) {
        attributes.push(*attr);
        head.node = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(head.node) else {
        return None;
    };
    let mut name = match reached(file, head, from.unwrap_or(head))? {
        Target::Binding(binding) => {
            let BindingKind::Import(import) = file.semantic.binding(binding).kind else {
                return None;
            };
            file.semantic.imported_name(import)
        }
        Target::Builtin => QualifiedName {
            root: Root::Absolute,
            path: format!("builtins.{}", ast.identifier(*id)),
        },
        Target::Implicit | Target::Undefined | Target::Starred => return None,
    };
    for attribute in attributes.into_iter().rev() {
        name.path.push('.');
        name.path.push_str(&ast.identifier(attribute));
    }
    Some(name)
}
