use crate::check::{container, signatures, site};
use crate::parser::full::check_keys::{Spelling, spells};
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Header, Tag, header};
use crate::parser::full::file_module::Word;
use crate::parser::full::{SourceFile, roles};
use crate::text::Span;
use crate::token::TokenKind;

pub struct Hits {
    pub wrong: Option<Span>,
    pub missing_call: Option<Span>,
    pub new_target: Option<Span>,
}

fn empty() -> Hits {
    Hits {
        wrong: None,
        missing_call: None,
        new_target: None,
    }
}

fn wrong(span: Span) -> Hits {
    Hits {
        wrong: Some(span),
        missing_call: None,
        new_target: None,
    }
}

fn call(tag: Tag) -> bool {
    matches!(tag, Tag::CallExpression)
}

pub(super) fn called(file: &SourceFile, stack: &Stack) -> bool {
    if let Some(frame) = stack.ancestor(0)
        && let Some(parent) = header(file, frame.parent)
        && call(parent.tag)
    {
        return site::role(frame.role, 10);
    }
    false
}

fn permitted(tag: Option<Tag>) -> bool {
    matches!(
        tag,
        Some(Tag::Constructor | Tag::FunctionDeclaration | Tag::FunctionExpression)
    )
}

fn identifier(tag: Tag) -> bool {
    matches!(tag, Tag::Identifier)
}

fn target(src: &[u8], key: &Header) -> bool {
    identifier(key.tag) && spells(src, key.span, Spelling::Scalar, b"target")
}

fn import_name(src: &[u8], file: &SourceFile, stack: &Stack, span: Span, key: &Header) -> Hits {
    let deferred = signatures::identifier(src, key, Word::Defer);
    let meta = signatures::identifier(src, key, Word::Meta);
    if !meta && !deferred {
        return wrong(key.span);
    }
    if deferred && !called(file, stack) {
        let missing = Span {
            start: span.stop,
            stop: span.stop,
        };
        return Hits {
            wrong: None,
            missing_call: Some(missing),
            new_target: None,
        };
    }
    empty()
}

fn new_name(src: &[u8], file: &SourceFile, stack: &Stack, span: Span, key: &Header) -> Hits {
    if !target(src, key) {
        return wrong(key.span);
    }
    if permitted(container::nearest(file, stack, false, 0)) {
        return empty();
    }
    Hits {
        wrong: None,
        missing_call: None,
        new_target: Some(span),
    }
}

fn meta(tag: Tag) -> bool {
    matches!(tag, Tag::MetaProperty)
}

pub(crate) fn check_meta_check(src: &[u8], file: &SourceFile, node: Handle, stack: &Stack) -> Hits {
    if let Some(info) = header(file, node)
        && meta(info.tag)
        && let Some(key) = roles::read(file, node, 4)
    {
        return match site::token(file, node) {
            Some(TokenKind::KwImport) => import_name(src, file, stack, info.span, &key),
            Some(TokenKind::KwNew) => new_name(src, file, stack, info.span, &key),
            _ => empty(),
        };
    }
    empty()
}
