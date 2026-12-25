use super::import_token::{Mode, take};
use super::{Frame, Reply, Step, TypeFrame, failed, pending, type_close};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Parsed, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

fn allowed(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::KwWith | TokenKind::KwAssert)
}

fn request(src: Input<'_, '_>, state: &Parser, q: Request, saved: usize) -> Step {
    let kw = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if !allowed(kw.kind) {
        return failed(ParseError::SyntaxError {
            offset: kw.span.start,
        });
    }
    Step::Call(
        Rule::Node(NodeRule::ImportAttributes),
        q,
        Frame::Types(Box::new(TypeFrame::Options(
            saved,
            q.pos,
            q.context.type_probe,
        ))),
    )
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let comma = match take(src, state, q.pos, TokenKind::Comma, Mode::Token) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let pos = match take(src, state, comma.stop, TokenKind::LeftBrace, Mode::Required) {
        Ok(span) => span.stop,
        Err(e) => return failed(e),
    };
    request(src, state, Request { pos, ..q }, saved)
}

fn close(src: Input<'_, '_>, state: &mut Parser, probe: bool, value: Parsed, pos: usize) -> Step {
    match type_close::read(src, state, pos, TokenKind::RightBrace, probe) {
        Ok(stop) => Step::Done(Ok(Value::At(value, stop))),
        Err(e) => failed(e),
    }
}

fn trailing(src: Input<'_, '_>, state: &mut Parser, probe: bool, value: Parsed) -> Step {
    let pos = match take(src, state, value.span.stop, TokenKind::Comma, Mode::Token) {
        Ok(span) => span.stop,
        Err(ParseError::Miss) => value.span.stop,
        Err(e) => return failed(e),
    };
    close(src, state, probe, value, pos)
}

pub(super) fn finish(
    src: Input<'_, '_>,
    state: &mut Parser,
    saved: usize,
    (pos, probe): (usize, bool),
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(value)) => trailing(src, state, probe, value),
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError { offset: pos }),
        Err(StageError::Pending(target)) => pending(state, saved, target),
        other => Step::Done(other),
    }
}
