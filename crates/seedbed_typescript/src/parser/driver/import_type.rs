use super::import_token::{Mode, take};
use super::{Frame, Reply, Step, TypeFrame, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, Parser, Request};
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::TokenKind;
use alloc::boxed::Box;

pub(super) fn start(q: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::ImportTypeBody),
        q,
        Frame::Types(Box::new(TypeFrame::ImportPlain(q))),
    )
}

fn prefixed(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let kw = match take(
        src,
        state,
        q.pos,
        TokenKind::KwTypeof,
        Mode::Word(q.context),
    ) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    Step::Call(
        Rule::Node(NodeRule::ImportTypeBody),
        Request { pos: kw.stop, ..q },
        Frame::Types(Box::new(TypeFrame::ImportOf(saved, kw.start, q.context))),
    )
}

pub(super) fn after_plain(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    reply: Reply,
) -> Step {
    match reply {
        Ok(item) => {
            state.log.imported();
            Step::Done(Ok(item))
        }
        Err(StageError::Parse(ParseError::Miss)) => prefixed(src, state, q),
        other => Step::Done(other),
    }
}

pub(super) fn after_of(
    state: &mut Parser,
    saved: usize,
    start: usize,
    context: Context,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(body)) => {
            state.log.imported();
            publish(
                state,
                Node {
                    span: Span {
                        start,
                        stop: body.span.stop,
                    },
                    context,
                    kind: Kind::TypeOfImport(body.id),
                },
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => {
            state.log.rewind(saved);
            failed(ParseError::Miss)
        }
        Err(StageError::Pending(target)) => pending(state, saved, target),
        other => Step::Done(other),
    }
}
