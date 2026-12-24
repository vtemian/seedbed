use super::container::owner as above;
use super::external::specifier;
use super::operand;
use super::signatures::identifier;
use super::site::token;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header, items};
use crate::parser::full::file_module::Word;
use crate::parser::full::roles::{first, locate, read};
use crate::text::Span;
use crate::token::TokenKind;

pub(super) mod marks;

fn keyword(tag: Tag) -> bool {
    matches!(tag, Tag::ImportKeyword)
}

fn meta(tag: Tag) -> bool {
    matches!(tag, Tag::MetaProperty)
}

fn import_type(tag: Tag) -> bool {
    matches!(tag, Tag::ImportType)
}

fn call(tag: Tag) -> bool {
    matches!(tag, Tag::CallExpression)
}

fn literal(tag: Tag) -> bool {
    matches!(tag, Tag::LiteralType)
}

fn text(tag: Tag) -> bool {
    matches!(tag, Tag::StringLiteral)
}

fn spread(tag: Tag) -> bool {
    matches!(tag, Tag::SpreadElement)
}

fn scope(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::SourceFile | Tag::ModuleBlock | Tag::ModuleDeclaration
    )
}

fn importing(kind: Option<TokenKind>) -> bool {
    matches!(kind, Some(TokenKind::KwImport))
}

pub(super) fn target(src: &[u8], file: &SourceFile, node: Handle) -> bool {
    if let Some(callee) = first(file, node, 10)
        && let Some(info) = header(file, callee)
    {
        if keyword(info.tag) {
            return true;
        }
        if meta(info.tag)
            && importing(token(file, callee))
            && let Some(name) = read(file, callee, 4)
        {
            return identifier(src, &name, Word::Defer);
        }
    }
    false
}

fn quoted(file: &SourceFile, arg: Handle, info: &Header) -> bool {
    if literal(info.tag)
        && let Some(value) = read(file, arg, 66)
    {
        return text(value.tag);
    }
    false
}

fn type_argument(file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(arg) = first(file, node, 75)
        && let Some(info) = header(file, arg)
        && !quoted(file, arg, &info)
    {
        return Some(marks::emit_type(info.span));
    }
    None
}

fn first_spread(file: &SourceFile, node: Handle, slot: usize) -> Option<Span> {
    let mut i = 0;
    while let Some(entry) = child(file, node, slot, i) {
        if let Some(info) = header(file, entry)
            && spread(info.tag)
        {
            return Some(info.span);
        }
        i += 1;
    }
    None
}

fn arguments(file: &SourceFile, node: Handle, info: &Header) -> Option<Issue> {
    if let Some(slot) = locate(file, node, 12)
        && items(file, node, slot).is_some()
    {
        return Some(marks::emit_call_type(info.span));
    }
    if let Some(slot) = locate(file, node, 13)
        && let Some(list) = items(file, node, slot)
    {
        if list.count == 0 || list.count > 2 {
            return Some(marks::emit_arity(info.span));
        }
        if let Some(span) = first_spread(file, node, slot) {
            return Some(marks::emit_spread(span));
        }
    }
    None
}

fn module(src: &[u8], file: &SourceFile, node: Handle, tag: Tag, path: &Stack) -> Option<Issue> {
    if let Some(source) = specifier(file, node, tag)
        && let Some(info) = header(file, source)
        && !text(info.tag)
        && let Some(outer) = above(file, path, 0)
        && scope(outer)
        && let Some(span) = operand::span(src, file, source)
    {
        return Some(marks::emit_module(span));
    }
    None
}

pub(crate) fn check_import_argument(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node) {
        if import_type(info.tag) {
            return type_argument(file, node);
        }
        if call(info.tag) {
            if target(src, file, node) {
                return arguments(file, node, &info);
            }
            return None;
        }
        return module(src, file, node, info.tag, path);
    }
    None
}
