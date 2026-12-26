use crate::check::operand;
use crate::parser::full::check_stack::Handle;
use crate::parser::full::check_view::{Tag, header};
use crate::parser::full::{SourceFile, roles};
use crate::text::Span;

#[derive(Clone, Copy)]
enum Status {
    Invalid,
    Optional,
    Writable,
}

fn wrapped(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::ParenthesizedExpression
            | Tag::NonNullExpression
            | Tag::AsExpression
            | Tag::SatisfiesExpression
            | Tag::TypeAssertionExpression
    )
}

fn access(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::Identifier | Tag::PropertyAccessExpression | Tag::ElementAccessExpression
    )
}

fn classify(tag: Tag, optional: bool) -> Status {
    if !access(tag) {
        return Status::Invalid;
    }
    if optional {
        Status::Optional
    } else {
        Status::Writable
    }
}

fn base(file: &SourceFile, mut node: Handle) -> Status {
    while let Some(info) = header(file, node) {
        if !wrapped(info.tag) {
            return classify(info.tag, info.flags.optional_chain);
        }
        let Some(inner) = roles::first(file, node, 10) else {
            return Status::Invalid;
        };
        node = inner;
    }
    Status::Invalid
}

pub struct Slots {
    pub invalid: Option<Span>,
    pub optional: Option<Span>,
}

pub(super) fn empty() -> Slots {
    Slots {
        invalid: None,
        optional: None,
    }
}

pub(super) fn check(src: &[u8], file: &SourceFile, node: Handle) -> Slots {
    match base(file, node) {
        Status::Invalid => Slots {
            invalid: operand::span(src, file, node),
            optional: None,
        },
        Status::Optional => Slots {
            invalid: None,
            optional: operand::span(src, file, node),
        },
        Status::Writable => empty(),
    }
}

pub(super) fn iteration(tag: Tag) -> bool {
    matches!(tag, Tag::ForInStatement | Tag::ForOfStatement)
}

fn expression(tag: Tag) -> bool {
    !matches!(
        tag,
        Tag::VariableDeclarationList | Tag::ArrayLiteralExpression | Tag::ObjectLiteralExpression
    )
}

pub(crate) fn check_loop_target(src: &[u8], file: &SourceFile, node: Handle) -> Slots {
    if let Some(info) = header(file, node)
        && iteration(info.tag)
        && let Some(init) = roles::first(file, node, 7)
        && let Some(initial) = header(file, init)
        && expression(initial.tag)
    {
        return check(src, file, init);
    }
    empty()
}
