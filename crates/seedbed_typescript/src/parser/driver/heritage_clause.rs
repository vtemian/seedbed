use super::import_token::{Mode, take};
use super::{Step, comma, failed, list, publish};
use crate::error::ParseError;
use crate::parser::full::{Kind, Node, Parser, Request};
use crate::parser::reader::Input;
use crate::text::Span;
use crate::token::TokenKind;

fn contents(
    src: Input<'_, '_>,
    state: &Parser,
    q: Request,
    saved: usize,
    lead: (bool, Span),
) -> Step {
    let owner = comma::Owner::Heritage(lead.0);
    comma::next(src, state.mode, owner, list::begin(saved, q, lead.1))
}

fn second(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    match take(
        src,
        state,
        q.pos,
        TokenKind::KwImplements,
        Mode::Word(q.context),
    ) {
        Ok(span) => contents(src, state, q, saved, (false, span)),
        Err(e) => failed(e),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    match take(
        src,
        state,
        q.pos,
        TokenKind::KwExtends,
        Mode::Word(q.context),
    ) {
        Ok(span) => contents(src, state, q, saved, (true, span)),
        Err(ParseError::Miss) => second(src, state, q),
        Err(e) => failed(e),
    }
}

pub(super) fn finish(state: &mut Parser, head: list::Head, is_extends: bool) -> Step {
    publish(
        state,
        Node {
            span: Span {
                start: head.start,
                stop: head.items.span.stop,
            },
            context: head.context,
            kind: Kind::HeritageClause(is_extends, head.items),
        },
    )
}
