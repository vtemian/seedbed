use super::accessor_check::{abstract_member, class_like, last_scalar};
use super::signatures::{has, identifier, parent};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Tag, child, header};
use crate::parser::full::file_module::Word;
use crate::parser::full::roles::read;
use crate::text::Span;

pub(super) mod marks;

fn async_tag(tag: Tag) -> bool {
    matches!(tag, Tag::AsyncKeyword)
}

fn bad_modifiers(file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(first) = child(file, node, 0, 0)
        && let Some(info) = header(file, first)
    {
        if !async_tag(info.tag) {
            return Some(info.span);
        }
        if child(file, node, 0, 1).is_some() {
            return Some(info.span);
        }
    }
    None
}

fn object_tail(src: &[u8], file: &SourceFile, node: Handle, stop: usize) -> Option<Issue> {
    if let Some(q) = read(file, node, 5) {
        return Some(marks::emit_optional(q.span));
    }
    if let Some(bang) = read(file, node, 24) {
        return Some(marks::emit_definite(bang.span));
    }
    if has(file, node, 21) {
        return None;
    }
    if let Some(last) = last_scalar(src, stop) {
        return Some(marks::emit_missing_body(last));
    }
    None
}

fn object_member(src: &[u8], file: &SourceFile, node: Handle, stop: usize) -> Option<Issue> {
    if let Some(span) = bad_modifiers(file, node) {
        return Some(marks::emit_object_modifiers(span));
    }
    object_tail(src, file, node, stop)
}

fn class_member(src: &[u8], file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(key) = read(file, node, 4) {
        if has(file, node, 23) && identifier(src, &key, Word::Constructor) {
            return Some(marks::emit_generator_name(key.span));
        }
        if abstract_member(file, node) && has(file, node, 21) {
            return Some(marks::emit_abstract_body(key.span));
        }
    }
    None
}

fn method_tag(tag: Tag) -> bool {
    matches!(tag, Tag::MethodDeclaration)
}

pub(super) fn object_tag(tag: Tag) -> bool {
    matches!(tag, Tag::ObjectLiteralExpression)
}

pub(crate) fn check_method_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && method_tag(info.tag)
        && let Some(p) = parent(path, 0)
        && let Some(owner) = header(file, p)
    {
        if object_tag(owner.tag) {
            return object_member(src, file, node, info.span.stop);
        }
        if class_like(owner.tag) {
            return class_member(src, file, node);
        }
    }
    None
}

#[cfg(test)]
#[path = "../../tests/unit/check/method_tests.rs"]
mod tests;
