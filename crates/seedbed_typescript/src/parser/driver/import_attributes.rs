use super::import_token::{Mode, take};
use super::{Step, comma, failed, list, publish, type_close};
use crate::error::ParseError;
use crate::parser::full::{Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

pub(super) fn contents(
    src: Input<'_, '_>,
    state: &Parser,
    q: Request,
    (saved, assertion): (usize, bool),
    left: Span,
) -> Step {
    let multiline = match scan(src, left.stop, Goal::Normal, state.mode) {
        Ok(first) => first.preceding_line_break(),
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let owner = comma::Owner::Attributes(assertion, multiline);
    comma::next(src, state.mode, owner, list::begin(saved, q, left))
}

fn colon(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    head: (usize, bool),
    pos: usize,
) -> Step {
    let colon = match take(src, state, pos, TokenKind::Colon, Mode::Required) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let left = match take(src, state, colon.stop, TokenKind::LeftBrace, Mode::Required) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    contents(src, state, q, head, left)
}

fn legacy(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    match take(
        src,
        state,
        q.pos,
        TokenKind::KwAssert,
        Mode::Word(q.context),
    ) {
        Ok(span) => colon(src, state, q, (saved, true), span.stop),
        Err(e) => failed(e),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    match take(src, state, q.pos, TokenKind::KwWith, Mode::Word(q.context)) {
        Ok(span) => colon(src, state, q, (saved, false), span.stop),
        Err(ParseError::Miss) => legacy(src, state, q),
        Err(e) => failed(e),
    }
}

pub(super) fn finish(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: list::Head,
    assertion: bool,
    multiline: bool,
) -> Step {
    let stop = match type_close::read(
        src,
        state,
        head.items.span.stop,
        TokenKind::RightBrace,
        head.context.type_probe,
    ) {
        Ok(stop) => stop,
        Err(e) => return failed(e),
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.start,
                stop,
            },
            context: head.context,
            kind: Kind::ImportAttributes(assertion, head.items, multiline),
        },
    )
}
