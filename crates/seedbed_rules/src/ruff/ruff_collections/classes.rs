use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Field, NodeType};
use seedbed_python_semantic::{BindingKind, Place, ScopeId, ScopeKind, SymbolId};

use crate::ruff::call_arguments;
use crate::ruff::constant_values;
use crate::ruff::ruff_collections::names;
use crate::ruff::truthiness;
use crate::ruff::typing_places;
use crate::run::FileContext;

const COPYING_BASES: [&str; 11] = [
    "pydantic.BaseModel",
    "pydantic.RootModel",
    "pydantic.BaseSettings",
    "pydantic.BaseConfig",
    "pydantic.generics.GenericModel",
    "pydantic.v1.BaseModel",
    "pydantic.v1.BaseSettings",
    "pydantic.v1.BaseConfig",
    "pydantic.v1.generics.GenericModel",
    "pydantic_settings.BaseSettings",
    "msgspec.Struct",
];

const STRUCTURES: [&str; 6] = [
    "ctypes.Structure",
    "ctypes.BigEndianStructure",
    "ctypes.LittleEndianStructure",
    "ctypes.Union",
    "ctypes.BigEndianUnion",
    "ctypes.LittleEndianUnion",
];

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AutoAttribs {
    True,
    False,
    Detected,
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Stdlib,
    Attrs(AutoAttribs),
}

pub(super) fn classes<'file>(file: &FileContext<'file>) -> impl Iterator<Item = NodeId> + 'file {
    file.ast.of_kind(NodeType::ClassDef)
}

pub(super) fn body<'file>(
    file: &FileContext<'file>,
    class: NodeId,
) -> impl Iterator<Item = NodeId> + 'file {
    let ast = file.ast;
    ast.children(class)
        .filter(move |child| ast.field(*child) == Some(Field::Body))
}

pub(super) fn dataclass_kind(file: &FileContext<'_>, class: NodeId) -> Option<(Kind, NodeId)> {
    let ast = file.ast;
    ast.children(class)
        .filter(|child| ast.field(*child) == Some(Field::DecoratorList))
        .find_map(|decorator| Some((decorator_kind(file, decorator)?, decorator)))
}

fn decorator_kind(file: &FileContext<'_>, decorator: NodeId) -> Option<Kind> {
    let call = call_arguments::call(file.ast, decorator);
    let func = call.map_or(decorator, |call| call.func);
    let name = names::of_node(file, func)?;
    if name.is("dataclasses.dataclass") {
        return Some(Kind::Stdlib);
    }
    let is_classic = ["attr.s", "attr.attributes", "attr.attrs"]
        .iter()
        .any(|path| name.is(path));
    let is_modern = ["attr", "attrs"].iter().any(|module| {
        ["define", "frozen", "mutable"]
            .iter()
            .any(|member| name.is(&format!("{module}.{member}")))
    });
    if !is_classic && !is_modern {
        return None;
    }
    let auto = match call {
        None if name.is("attr.s") => AutoAttribs::False,
        None => AutoAttribs::Detected,
        Some(call) => call
            .keyword("auto_attribs")
            .map_or(AutoAttribs::Detected, |(_, value)| {
                auto_attribs(file, value)
            }),
    };
    Some(Kind::Attrs(auto))
}

fn auto_attribs(file: &FileContext<'_>, value: NodeId) -> AutoAttribs {
    if constant_values::is_true(file.ast, value) {
        return AutoAttribs::True;
    }
    if crate::ruff::literals::is_none(file.ast, value) {
        return AutoAttribs::Detected;
    }
    if is_literal(file, value) {
        AutoAttribs::False
    } else {
        AutoAttribs::Unknown
    }
}

fn is_literal(file: &FileContext<'_>, value: NodeId) -> bool {
    matches!(
        file.ast.kind(value),
        NodeKind::Expr(
            Expr::Constant { .. }
                | Expr::List { .. }
                | Expr::Tuple { .. }
                | Expr::Set { .. }
                | Expr::Dict { .. }
                | Expr::Lambda { .. }
                | Expr::GeneratorExp { .. }
        )
    )
}

pub(super) fn is_frozen(file: &FileContext<'_>, decorator: NodeId) -> bool {
    let call = call_arguments::call(file.ast, decorator);
    let func = call.map_or(decorator, |call| call.func);
    let Some(name) = names::of_node(file, func) else {
        return false;
    };
    if name.is("attr.frozen") || name.is("attrs.frozen") {
        return true;
    }
    name.is("dataclasses.dataclass")
        && call
            .and_then(|call| call.keyword("frozen"))
            .is_some_and(|(_, value)| {
                is_literal(file, value) && truthiness::of(file, Place::file(value)) != Some(false)
            })
}

pub(super) fn is_dataclass_field(file: &FileContext<'_>, func: NodeId, kind: Kind) -> bool {
    let paths: &[&str] = match kind {
        Kind::Stdlib => &["dataclasses.field"],
        Kind::Attrs(_) => &[
            "attrs.field",
            "attrs.Factory",
            "attr.ib",
            "attr.attr",
            "attr.attrib",
            "attr.field",
            "attr.Factory",
        ],
    };
    names::of_node(file, func).is_some_and(|name| paths.iter().any(|path| name.is(path)))
}

pub(super) fn is_class_var(file: &FileContext<'_>, annotation: NodeId) -> bool {
    is_typing_member(file, annotation, "ClassVar")
}

pub(super) fn is_typing_member(file: &FileContext<'_>, annotation: NodeId, member: &str) -> bool {
    let head = without_subscript(file, annotation);
    match names::of_node(file, head) {
        Some(name) => typing_places::typing_member(&name) == Some(member),
        None => is_imported_later(file, head, member),
    }
}

fn is_imported_later(file: &FileContext<'_>, node: NodeId, member: &str) -> bool {
    let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(node) else {
        return false;
    };
    let written = file.ast.identifier(*id);
    typing_places::imported_as(file, &[member]).contains(&written)
}

pub(super) fn without_subscript(file: &FileContext<'_>, node: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Subscript { value, .. }) = file.ast.kind(node) {
        return *value;
    }
    node
}

pub(super) fn attribute_binding(
    file: &FileContext<'_>,
    node: NodeId,
    from: ScopeId,
) -> Option<NodeId> {
    let mut attributes = Vec::new();
    let mut head = node;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = file.ast.kind(head) {
        attributes.push(*attr);
        head = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(head) else {
        return None;
    };
    let mut symbol = visible(file, &file.ast.identifier(*id), from)?;
    for attribute in attributes.into_iter().rev() {
        let class = class_of(file, symbol)?;
        let scope = class_scope(file, class)?;
        symbol = file
            .semantic
            .symbol_named(scope, &file.ast.identifier(attribute))?;
    }
    class_of(file, symbol)
}

fn visible(file: &FileContext<'_>, name: &str, from: ScopeId) -> Option<SymbolId> {
    let mut next = Some(from);
    while let Some(id) = next {
        let scope = file.semantic.scope(id);
        if (id == from || scope.kind != ScopeKind::Class)
            && let Some(symbol) = file.semantic.symbol_named(id, name)
        {
            return Some(symbol);
        }
        next = scope.parent;
    }
    None
}

fn class_of(file: &FileContext<'_>, symbol: SymbolId) -> Option<NodeId> {
    let last = file
        .semantic
        .symbol(symbol)
        .bindings
        .iter()
        .rev()
        .find(|id| file.semantic.binding(**id).kind != BindingKind::Declaration)?;
    let binding = file.semantic.binding(*last);
    (binding.kind == BindingKind::Class).then_some(binding.place.node)
}

pub(super) fn class_scope(file: &FileContext<'_>, class: NodeId) -> Option<ScopeId> {
    let first = body(file, class).next()?;
    file.semantic.scope_of(Place::file(first))
}

pub(super) fn is_descriptor(file: &FileContext<'_>, func: NodeId) -> bool {
    let module = file.semantic.module_scope();
    let Some(scope) =
        attribute_binding(file, func, module).and_then(|class| class_scope(file, class))
    else {
        return false;
    };
    ["__get__", "__set__", "__delete__"].iter().any(|method| {
        file.semantic
            .symbol_named(scope, method)
            .and_then(|symbol| file.semantic.symbol(symbol).bindings.last())
            .is_some_and(|last| file.semantic.binding(*last).kind == BindingKind::Function)
    })
}

fn any_base(file: &FileContext<'_>, class: NodeId, paths: &[&str]) -> bool {
    let ast = file.ast;
    let mut waiting = vec![class];
    let mut seen = std::collections::HashSet::from([class.0]);
    while let Some(next) = waiting.pop() {
        let NodeKind::Stmt(Stmt::ClassDef { bases, .. }) = ast.kind(next) else {
            continue;
        };
        for base in ast.list(*bases) {
            let base = without_subscript(file, *base);
            if names::of_node(file, base).is_some_and(|name| paths.iter().any(|path| name.is(path)))
            {
                return true;
            }
            if let Some(parent) = attribute_binding(file, base, file.semantic.module_scope())
                && seen.insert(parent.0)
            {
                waiting.push(parent);
            }
        }
    }
    false
}

pub(super) fn copies_defaults(file: &FileContext<'_>, class: NodeId) -> bool {
    any_base(file, class, &COPYING_BASES) || any_base(file, class, &["sqlmodel.SQLModel"])
}

pub(super) fn is_structure(file: &FileContext<'_>, class: NodeId) -> bool {
    any_base(file, class, &STRUCTURES)
}
