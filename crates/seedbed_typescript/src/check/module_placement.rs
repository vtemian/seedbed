use super::modifier_check::ambient_module;
use super::operand::token_at;
use super::signatures::parent;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, Value, field, header};
use crate::parser::full::roles::read;
use crate::text::Span;

pub(super) mod marks;

enum Element {
    Import,
    Export,
    Assignment,
    Module,
    Other,
}

fn element(tag: Tag) -> Element {
    if matches!(tag, Tag::ImportDeclaration | Tag::ImportEqualsDeclaration) {
        return Element::Import;
    }
    if matches!(tag, Tag::ExportDeclaration) {
        return Element::Export;
    }
    if matches!(tag, Tag::ExportAssignment) {
        return Element::Assignment;
    }
    if matches!(tag, Tag::ModuleDeclaration) {
        return Element::Module;
    }
    Element::Other
}

pub(super) fn flag(file: &SourceFile, node: Handle, slot: usize) -> bool {
    if let Some(entry) = field(file, node, slot)
        && let Value::Flag(value) = entry.value
    {
        return value;
    }
    false
}

fn misplaced(src: &[u8], file: &SourceFile, node: Handle, info: &Header) -> Option<Issue> {
    if let Some(span) = token_at(src, file, info.span.start) {
        match element(info.tag) {
            Element::Import => return Some(marks::emit_import(span)),
            Element::Export => return Some(marks::emit_export(span)),
            Element::Assignment => {
                if flag(file, node, 1) {
                    return Some(marks::emit_assignment(span));
                }
                return Some(marks::emit_default(span));
            }
            Element::Module => {
                if ambient_module(file, node, info) {
                    return Some(marks::emit_module(span));
                }
                return Some(marks::emit_namespace(span));
            }
            Element::Other => {}
        }
    }
    None
}

fn scope(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::SourceFile | Tag::ModuleBlock | Tag::ModuleDeclaration
    )
}

fn module(tag: Tag) -> bool {
    matches!(tag, Tag::ModuleDeclaration)
}

fn identifier(tag: Tag) -> bool {
    matches!(tag, Tag::Identifier)
}

fn keyword(file: &SourceFile, node: Handle, info: &Header) -> Option<Span> {
    if module(info.tag)
        && !info.flags.namespace_keyword
        && !info.flags.global
        && let Some(key) = read(file, node, 4)
        && identifier(key.tag)
    {
        return Some(key.span);
    }
    None
}

pub(crate) fn check_module_placement(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && let Some(above) = parent(path, 0)
        && let Some(outer) = header(file, above)
    {
        if !scope(outer.tag) {
            return misplaced(src, file, node, &info);
        }
        if let Some(span) = keyword(file, node, &info) {
            return Some(marks::emit_keyword(span));
        }
    }
    None
}
