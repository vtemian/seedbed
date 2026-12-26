use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Field, NodeType};
use seedbed_python_semantic::{BindingKind, Place};

use crate::ruff::call_arguments;
use crate::ruff::class_bases;
use crate::ruff::constant_values;
use crate::ruff::seen_name::{self, When};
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
    let name = seen_name::qualified_name(file, Place::file(func))?;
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
    let Some(name) = seen_name::qualified_name(file, Place::file(func)) else {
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
    seen_name::qualified_name(file, Place::file(func))
        .is_some_and(|name| paths.iter().any(|path| name.is(path)))
}

pub(super) fn is_class_var(file: &FileContext<'_>, read: (NodeId, When)) -> bool {
    is_typing_member(file, read, "ClassVar")
}

pub(super) fn is_typing_member(
    file: &FileContext<'_>,
    (annotation, when): (NodeId, When),
    member: &str,
) -> bool {
    let head = without_subscript(file, annotation);
    typing_places::is_typing_when(file, (Place::file(head), when), member)
}

pub(super) fn without_subscript(file: &FileContext<'_>, node: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Subscript { value, .. }) = file.ast.kind(node) {
        return *value;
    }
    node
}

pub(super) fn is_descriptor(file: &FileContext<'_>, func: NodeId) -> bool {
    let Some(class) = class_bases::local_class(file, func, When::End) else {
        return false;
    };
    ["__get__", "__set__", "__delete__"].iter().any(|method| {
        class_bases::member(file, class, method)
            .is_some_and(|binding| binding.kind == BindingKind::Function)
    })
}

pub(super) fn copies_defaults(file: &FileContext<'_>, class: NodeId) -> bool {
    class_bases::any_named_base(file, (class, When::End), &COPYING_BASES)
        || class_bases::any_named_base(file, (class, When::End), &["sqlmodel.SQLModel"])
}

pub(super) fn is_structure(file: &FileContext<'_>, class: NodeId) -> bool {
    class_bases::any_named_base(file, (class, When::End), &STRUCTURES)
}
