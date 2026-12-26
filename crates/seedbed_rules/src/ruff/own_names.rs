use std::borrow::Cow;

use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_semantic::{BindingKind, QualifiedName, Root, Target};

use crate::ruff::sites::Site;
use crate::ruff::{call_arguments, seen_name};
use crate::run::FileContext;

pub(super) fn callee<'found>(
    file: &'found FileContext<'_>,
    site: Site<'_>,
) -> Option<Cow<'found, QualifiedName>> {
    let known = seen_name::callee(file, site);
    if known
        .as_ref()
        .is_some_and(|name| name.root == Root::Absolute)
    {
        return known;
    }
    let call = call_arguments::call(site.ast, site.node)?;
    of_head(file, site, call.func).map(Cow::Owned).or(known)
}

pub(super) fn name_of(
    file: &FileContext<'_>,
    site: Site<'_>,
    expression: NodeId,
) -> Option<QualifiedName> {
    let known = seen_name::qualified_name(file, site.place(expression));
    if known
        .as_ref()
        .is_some_and(|name| name.root == Root::Absolute)
    {
        return known;
    }
    of_head(file, site, expression).or(known)
}

fn of_head(file: &FileContext<'_>, site: Site<'_>, expression: NodeId) -> Option<QualifiedName> {
    let ast = site.ast;
    let mut head = expression;
    while let NodeKind::Expr(Expr::Attribute { value, .. }) = ast.kind(head) {
        head = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(head) else {
        return None;
    };
    let place = site.place(head);
    let Some(Target::Binding(seen)) = seen_name::reached(file, place, place) else {
        return None;
    };
    let binding = file.semantic.binding(seen);
    let mut name = if let BindingKind::Import(import) = binding.kind {
        absolute(file, file.semantic.imported_name(import))
    } else if matches!(binding.kind, BindingKind::Function | BindingKind::Class) {
        let mut path = module_name(file)?;
        path.push('.');
        path.push_str(&ast.identifier(*id));
        QualifiedName {
            root: Root::Absolute,
            path,
        }
    } else {
        return None;
    };
    let mut attributes = Vec::new();
    let mut node = expression;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(node) {
        attributes.push(*attr);
        node = *value;
    }
    for attribute in attributes.iter().rev() {
        name.path.push('.');
        name.path.push_str(&ast.identifier(*attribute));
    }
    Some(name)
}

fn module_name(file: &FileContext<'_>) -> Option<String> {
    let base = file.place.path.rsplit('/').next()?;
    let stem = base.split('.').next()?;
    let Some(module) = file.module else {
        return Some(stem.to_owned());
    };
    if stem == "__init__" {
        return Some(format!("{}.__init__", module.name));
    }
    Some(module.name.clone())
}

fn absolute(file: &FileContext<'_>, name: QualifiedName) -> QualifiedName {
    let Root::Relative(level) = name.root else {
        return name;
    };
    let Some(module) = module_name(file) else {
        return name;
    };
    let parts: Vec<&str> = module.split('.').collect();
    let kept = usize::try_from(level)
        .ok()
        .and_then(|level| parts.len().checked_sub(level))
        .and_then(|kept| parts.get(..kept));
    match kept {
        Some(kept) if !kept.is_empty() => QualifiedName {
            root: Root::Absolute,
            path: format!("{}.{}", kept.join("."), name.path),
        },
        Some(_) | None => name,
    }
}
