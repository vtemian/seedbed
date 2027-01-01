use crate::check::operand;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header};
use crate::text::Span;

mod nullish;

pub struct Slots {
    pub coalescing: Option<Span>,
    pub optional_tag: Option<Span>,
    pub delete_operand: Option<Span>,
    pub delete_private: Option<Span>,
}

fn template(file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(literal) = child(file, node, 3, 0)
        && let Some(info) = header(file, literal)
    {
        return Some(info.span);
    }
    None
}

fn tagged(tag: Tag) -> bool {
    matches!(tag, Tag::TaggedTemplateExpression)
}

fn optional_tag(file: &SourceFile, node: Handle, info: &Header) -> Option<Span> {
    if tagged(info.tag) && (info.flags.optional_chain || child(file, node, 1, 0).is_some()) {
        return template(file, node);
    }
    None
}

fn grouping(tag: Tag) -> bool {
    matches!(tag, Tag::ParenthesizedExpression)
}

pub(super) fn outside(file: &SourceFile, path: &Stack) -> Option<Tag> {
    let mut i = 0;
    while i < path.depth() {
        if let Some(frame) = path.ancestor(i)
            && let Some(info) = header(file, frame.parent)
            && !grouping(info.tag)
        {
            return Some(info.tag);
        }
        i += 1;
    }
    None
}

pub(super) fn deleted(parent: Option<Tag>) -> bool {
    matches!(parent, Some(Tag::DeleteExpression))
}

fn candidate(tag: Tag, private: bool) -> bool {
    !matches!(
        tag,
        Tag::ParenthesizedExpression | Tag::ElementAccessExpression
    ) && matches!(tag, Tag::PropertyAccessExpression) == private
}

fn private_name(tag: Tag) -> bool {
    matches!(tag, Tag::PrivateIdentifier)
}

fn private_key(file: &SourceFile, node: Handle) -> bool {
    if let Some(key) = child(file, node, 2, 0)
        && let Some(info) = header(file, key)
    {
        return private_name(info.tag);
    }
    false
}

pub(crate) fn deletion(
    src: &[u8],
    file: &SourceFile,
    item: (Handle, Tag),
    path: &Stack,
    private: bool,
) -> Option<Span> {
    let (node, tag) = item;
    if candidate(tag, private) && deleted(outside(file, path)) {
        if private && !private_key(file, node) {
            return None;
        }
        return operand::span(src, file, node);
    }
    None
}

pub(crate) fn check_operator_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    path: &Stack,
) -> Slots {
    Slots {
        coalescing: nullish::check(file, node, info, path),
        optional_tag: optional_tag(file, node, info),
        delete_operand: deletion(src, file, (node, info.tag), path, false),
        delete_private: deletion(src, file, (node, info.tag), path, true),
    }
}

#[cfg(test)]
#[path = "../../tests/unit/check/operator_tests.rs"]
mod tests;
