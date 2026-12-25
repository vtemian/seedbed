use super::import_token::{self, Mode};
use super::list::{self, Head};
use super::{ClassFrame, Frame, Reply, Step, failed, pending, type_close};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Parser, Request};
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::TokenKind;
use alloc::boxed::Box;

fn member(head: Head) -> Step {
    let child = Request {
        pos: head.items.span.stop,
        depth: head.depth,
        context: head.context,
    };
    Step::Call(
        Rule::Node(NodeRule::ClassElement),
        child,
        Frame::Classes(Box::new(ClassFrame::Body(head))),
    )
}

fn close(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let stop = match type_close::required(src, state, head.items.span.stop, TokenKind::RightBrace) {
        Ok(stop) => stop,
        Err(e) => return failed(e),
    };
    let span = Span {
        start: head.start,
        stop,
    };
    Step::Done(Ok(Value::Delimited(span, head.items)))
}

pub(super) fn after_member(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(n)) => member(list::append(head, n, n.span.stop, false)),
        Err(StageError::Parse(ParseError::Miss)) => close(src, state, head),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let left = match import_token::take(src, state, q.pos, TokenKind::LeftBrace, Mode::Token) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    member(list::begin(saved, q, left))
}
