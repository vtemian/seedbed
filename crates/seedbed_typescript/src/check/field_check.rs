use super::accessor_check::class_like;
use super::modifiers::collect;
use super::operand;
use super::signatures::parent;
use crate::parser::full::SourceFile;
use crate::parser::full::check_keys::{Spelling, spells};
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, header};
use crate::parser::full::roles::{first, read};
use crate::text::Span;

pub(super) mod marks;

pub struct Hits {
    pub problem: Option<Issue>,
    pub initializer: Option<Span>,
}

fn declared(tag: Tag) -> bool {
    matches!(tag, Tag::PropertyDeclaration)
}

fn signature(tag: Tag) -> bool {
    matches!(tag, Tag::PropertySignature)
}

fn computed(tag: Tag) -> bool {
    matches!(tag, Tag::ComputedPropertyName)
}

fn membership(tag: Tag) -> bool {
    matches!(tag, Tag::InKeyword)
}

fn text(tag: Tag) -> bool {
    matches!(tag, Tag::StringLiteral)
}

fn interface(tag: Tag) -> bool {
    matches!(tag, Tag::InterfaceDeclaration)
}

fn literal(tag: Tag) -> bool {
    matches!(tag, Tag::TypeLiteral)
}

fn mapped(file: &SourceFile, name: Handle, tag: Tag) -> bool {
    if computed(tag)
        && let Some(value) = first(file, name, 10)
        && let Some(op) = read(file, value, 101)
    {
        return membership(op.tag);
    }
    false
}

fn initialized(src: &[u8], file: &SourceFile, node: Handle, outer: Tag) -> Option<Issue> {
    if let Some(value) = first(file, node, 7)
        && let Some(span) = operand::span(src, file, value)
    {
        if interface(outer) {
            return Some(marks::emit_interface_initializer(span));
        }
        if literal(outer) {
            return Some(marks::emit_type_initializer(span));
        }
    }
    None
}

fn constructor_name(src: &[u8], name: &Header) -> bool {
    text(name.tag) && spells(src, name.span, Spelling::Quoted, b"constructor")
}

fn optional_accessor(file: &SourceFile, node: Handle) -> Option<Span> {
    if collect(file, node).accessor
        && let Some(mark) = read(file, node, 5)
    {
        return Some(mark.span);
    }
    None
}

fn settled(file: &SourceFile, node: Handle, ambient: bool) -> bool {
    if ambient {
        return true;
    }
    let seen = collect(file, node);
    seen.in_static.is_some() || seen.is_abstract
}

fn definite(file: &SourceFile, node: Handle, info: &Header, outer: Tag) -> Option<Issue> {
    if let Some(bang) = read(file, node, 24) {
        if first(file, node, 7).is_some() {
            return Some(marks::emit_definite_initializer(bang.span));
        }
        if first(file, node, 6).is_none() {
            return Some(marks::emit_definite_type(bang.span));
        }
        if !class_like(outer) || settled(file, node, info.flags.ambient) {
            return Some(marks::emit_definite_context(bang.span));
        }
    }
    None
}

fn member(src: &[u8], file: &SourceFile, node: Handle, name: &Header, outer: Tag) -> Option<Issue> {
    if class_like(outer) {
        if constructor_name(src, name) {
            return Some(marks::emit_constructor_name(name.span));
        }
        if let Some(span) = optional_accessor(file, node) {
            return Some(marks::emit_optional_accessor(span));
        }
    }
    None
}

pub(crate) fn check_field_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && (declared(info.tag) || signature(info.tag))
        && let Some(owner) = parent(path, 0)
        && let Some(outer) = header(file, owner)
        && let Some(key) = first(file, node, 4)
        && let Some(name) = header(file, key)
        && !mapped(file, key, name.tag)
    {
        if signature(info.tag) {
            return initialized(src, file, node, outer.tag);
        }
        if let Some(issue) = member(src, file, node, &name, outer.tag) {
            return Some(issue);
        }
        return definite(file, node, &info, outer.tag);
    }
    None
}

fn abstract_initializer(file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(info) = header(file, node)
        && declared(info.tag)
        && let Some(name) = read(file, node, 4)
        && first(file, node, 7).is_some()
        && collect(file, node).is_abstract
    {
        return Some(name.span);
    }
    None
}

pub(crate) fn check_fields(src: &[u8], file: &SourceFile, node: Handle, path: &Stack) -> Hits {
    Hits {
        problem: check_field_check(src, file, node, path),
        initializer: abstract_initializer(file, node),
    }
}
