pub(crate) mod accessor_check;
pub(crate) mod ambient_check;
pub(crate) mod ambient_module_check;
pub(crate) mod angle_list;
pub(crate) mod attribute;
pub(crate) mod attribute_check;
pub(crate) mod class_member_check;
pub(crate) mod class_private;
pub(crate) mod constructor_check;
pub(crate) mod container;
pub(crate) mod decorator_check;
pub(crate) mod dialect;
pub(crate) mod directives;
pub(crate) mod dynamic_name;
pub(crate) mod external;
pub(crate) mod field_check;
pub(crate) mod flow;
pub(crate) mod form_check;
pub(crate) mod generator_check;
pub(crate) mod generic_parameter;
pub(crate) mod heritage_check;
pub(crate) mod import_argument;
pub(crate) mod import_clause_check;
pub(crate) mod index;
pub(crate) mod jsdoc_type_check;
pub(crate) mod jump;
pub(crate) mod loop_head;
pub(crate) mod member_modifier;
pub(crate) mod meta;
pub(crate) mod method_check;
pub(crate) mod modifier_check;
pub(crate) mod modifiers;
pub(crate) mod module_placement;
pub(crate) mod name_chain;
pub(crate) mod namespace_check;
pub(crate) mod number_key;
pub(crate) mod object_check;
pub(crate) mod observe;
pub(crate) mod operand;
pub(crate) mod operator;
pub(crate) mod overload_check;
pub(crate) mod parameter_check;
pub(crate) mod parameter_property;
pub(crate) mod pattern;
pub(crate) mod predicate_check;
pub(crate) mod predicate_walk;
pub(crate) mod private_check;
pub(crate) mod property_key;
pub(crate) mod receiver_check;
pub(crate) mod reference;
pub(crate) mod regex;
pub(crate) mod reserved_type_name;
pub(crate) mod signatures;
pub(crate) mod site;
pub(crate) mod strict;
pub(crate) mod strict_names;
pub(crate) mod super_check;
pub(crate) mod suspension;
pub(crate) mod tuple;
pub(crate) mod type_context;
pub(crate) mod type_operator_check;
pub(crate) mod variable_binding;
pub(crate) mod variable_context;
pub(crate) mod variable_list;
pub(crate) mod write;

#[cfg(test)]
#[path = "../tests/unit/check/choice_tests.rs"]
mod choice_tests;

#[cfg(test)]
#[path = "../tests/unit/check/declaration_tests.rs"]
mod declaration_tests;
#[cfg(test)]
#[path = "../tests/unit/check/form_tests.rs"]
mod form_tests;

#[cfg(test)]
#[path = "../tests/unit/check/type_choice.rs"]
mod type_choice;

use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::Handle;
use crate::parser::full::check_view::{Tag, child, header};
use crate::text::Span;
use crate::tree::walk::{Event, Walk};
use crate::tree::{Arena, Items, NodeId, NodeKind, Tree};

#[derive(Clone, Copy)]
pub enum CheckError {
    DuplicateJsxAttribute { offset: usize },
    InvalidTree,
    InvalidSpan,
}

fn earlier(a: Option<usize>, b: Option<usize>) -> Option<usize> {
    let Some(x) = a else {
        return b;
    };
    let Some(y) = b else {
        return a;
    };
    if x <= y { a } else { b }
}

fn attribute_name(src: &[u8], arena: &Arena, id: NodeId) -> Result<Option<Span>, CheckError> {
    let Some(attr) = arena.node(id) else {
        return Err(CheckError::InvalidTree);
    };
    let NodeKind::JsxAttribute { name, .. } = attr.kind else {
        return Ok(None);
    };
    let Some(key) = arena.node(name) else {
        return Err(CheckError::InvalidTree);
    };
    let span = key.span;
    if span.start > span.stop || span.stop > src.len() {
        return Err(CheckError::InvalidSpan);
    }
    Ok(Some(span))
}

pub(crate) fn same_name(src: &[u8], a: Span, b: Span) -> bool {
    src[a.start..a.stop] == src[b.start..b.stop]
}

fn seen(
    src: &[u8],
    arena: &Arena,
    attrs: &Items,
    limit: usize,
    key: Span,
) -> Result<bool, CheckError> {
    let mut i = 0;
    while i < limit {
        if let Some(prev) = attribute_name(src, arena, attrs.values[i])?
            && same_name(src, prev, key)
        {
            return Ok(true);
        }
        i += 1;
    }
    Ok(false)
}

fn duplicate_at(
    src: &[u8],
    arena: &Arena,
    attrs: &Items,
    i: usize,
) -> Result<Option<usize>, CheckError> {
    let Some(key) = attribute_name(src, arena, attrs.values[i])? else {
        return Ok(None);
    };
    if seen(src, arena, attrs, i, key)? {
        Ok(Some(key.start))
    } else {
        Ok(None)
    }
}

fn is_enum_member(tag: Tag) -> bool {
    matches!(tag, Tag::EnumMember)
}

fn is_private_identifier(tag: Tag) -> bool {
    matches!(tag, Tag::PrivateIdentifier)
}

pub(crate) fn check_enum_member_check(file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(info) = header(file, node)
        && is_enum_member(info.tag)
        && let Some(key) = child(file, node, 0, 0)
        && let Some(name) = header(file, key)
        && is_private_identifier(name.tag)
    {
        return Some(name.span);
    }
    None
}

fn check_duplicate_jsx_attribute(
    src: &[u8],
    arena: &Arena,
    id: NodeId,
) -> Result<Option<usize>, CheckError> {
    let Some(node) = arena.node(id) else {
        return Err(CheckError::InvalidTree);
    };
    let NodeKind::JsxAttributes { properties } = &node.kind else {
        return Ok(None);
    };
    let mut best = None;
    let mut i = 0;
    while i < properties.values.len() {
        let candidate = duplicate_at(src, arena, properties, i)?;
        best = earlier(best, candidate);
        i += 1;
    }
    Ok(best)
}

pub fn check(src: &[u8], file: &Tree) -> Result<(), CheckError> {
    let mut walk = Walk::from_root(file.root);
    let mut best = None;
    loop {
        match walk.next(&file.arena) {
            Ok(Some(Event::Enter(id))) => {
                let candidate = check_duplicate_jsx_attribute(src, &file.arena, id)?;
                best = earlier(best, candidate);
            }
            Ok(Some(Event::Leave(_))) => {}
            Ok(None) => break,
            Err(_) => return Err(CheckError::InvalidTree),
        }
    }
    match best {
        Some(offset) => Err(CheckError::DuplicateJsxAttribute { offset }),
        None => Ok(()),
    }
}
