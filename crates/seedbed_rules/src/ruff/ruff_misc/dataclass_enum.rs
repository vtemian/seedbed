use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{BindingId, BindingKind, Place, Target};

use crate::diagnostic::Diagnostics;
use crate::ruff::decorators;
use crate::ruff::{reached_binding, seen_name, star_builtins, target_version};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const ENUMS: &[&str] = &[
    "enum.Enum",
    "enum.Flag",
    "enum.IntEnum",
    "enum.IntFlag",
    "enum.StrEnum",
    "enum.ReprEnum",
    "enum.CheckEnum",
];

const ATTRS: &[&str] = &[
    "attrs.define",
    "attrs.frozen",
    "attrs.mutable",
    "attr.define",
    "attr.frozen",
    "attr.mutable",
    "attr.s",
    "attr.attributes",
    "attr.attrs",
];

pub(super) const DATACLASS_ENUM: Rule = Rule {
    name: "dataclass-enum",
    summary: "an enum decorated with @dataclass",
    advice: "remove @dataclass or the Enum base",
    origin: Origin::Ruff("RUF049"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for class in file.ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef {
            bases,
            decorator_list,
            ..
        }) = file.ast.kind(class)
        else {
            continue;
        };
        if bases.len == 0 {
            continue;
        }
        let decorators = file.ast.list(*decorator_list);
        let Some(decorator) = stdlib_dataclass(file, decorators) else {
            continue;
        };
        if is_enumeration(file, class) {
            let message = "an enum class should not be decorated with `@dataclass`";
            found.push_range(
                &file.place,
                decorators::with_at(file, decorator),
                message.to_owned(),
            );
        }
    }
}

fn stdlib_dataclass(file: &FileContext<'_>, decorators: &[NodeId]) -> Option<NodeId> {
    for decorator in decorators {
        let called = unwrapped_call(file, *decorator);
        let Some(name) = star_builtins::qualified_name(file, called) else {
            continue;
        };
        if name.is("dataclasses.dataclass") {
            return Some(*decorator);
        }
        if ATTRS.iter().any(|path| name.is(path)) {
            return None;
        }
    }
    None
}

fn unwrapped_call(file: &FileContext<'_>, node: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(node) {
        *func
    } else {
        node
    }
}

fn is_enumeration(file: &FileContext<'_>, class: NodeId) -> bool {
    let mut seen = HashSet::new();
    let mut waiting = vec![class];
    while let Some(next) = waiting.pop() {
        let NodeKind::Stmt(Stmt::ClassDef { bases, .. }) = file.ast.kind(next) else {
            continue;
        };
        for base in file.ast.list(*bases) {
            let base = if let NodeKind::Expr(Expr::Subscript { value, .. }) = file.ast.kind(*base) {
                *value
            } else {
                *base
            };
            let named = star_builtins::qualified_name(file, base);
            if named.is_some_and(|name| ENUMS.iter().any(|path| name.is(path))) {
                return true;
            }
            if let Some(local) = local_class(file, (base, class))
                && seen.insert(local.0)
            {
                waiting.push(local);
            }
        }
    }
    false
}

fn local_class(file: &FileContext<'_>, (base, reader): (NodeId, NodeId)) -> Option<NodeId> {
    let mut attributes = Vec::new();
    let mut node = base;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = file.ast.kind(node) {
        attributes.push(*attr);
        node = *value;
    }
    let binding = file.semantic.binding(bound(file, (node, reader))?);
    if binding.kind != BindingKind::Class || binding.place.quoted.is_some() {
        return None;
    }
    let mut class = binding.place.node;
    for attribute in attributes.into_iter().rev() {
        class = inner_class(file, class, &file.ast.identifier(attribute))?;
    }
    Some(class)
}

fn bound(file: &FileContext<'_>, (name, reader): (NodeId, NodeId)) -> Option<BindingId> {
    if !target_version::is_stub(file) {
        return reached_binding::resolve(file, Place::file(name)).map(|found| found.id);
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(name) else {
        return None;
    };
    let text = file.ast.identifier(*id);
    match seen_name::target(file, Place::file(reader), &text) {
        Target::Binding(id) => Some(id),
        Target::Implicit | Target::Builtin | Target::Undefined | Target::Starred => None,
    }
}

fn inner_class(file: &FileContext<'_>, class: NodeId, wanted: &str) -> Option<NodeId> {
    let NodeKind::Stmt(Stmt::ClassDef { body, .. }) = file.ast.kind(class) else {
        return None;
    };
    file.ast.list(*body).iter().rev().copied().find(|node| {
        matches!(
            file.ast.kind(*node),
            NodeKind::Stmt(Stmt::ClassDef { name, .. }) if file.ast.identifier(*name) == wanted
        )
    })
}
