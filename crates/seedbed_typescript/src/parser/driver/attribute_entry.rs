use super::import_token::{Mode, take};
use super::{Frame, Reply, Step, TypeFrame, failed, missing_expression, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::keyword_head::parse_identifier_or_keyword;
use crate::parser::named::export_string;
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::TokenKind;

#[derive(Clone, Copy)]
pub(super) struct Head {
    saved: usize,
    context: Context,
    key: Parsed,
    pos: usize,
}

fn colon(src: &[u8], state: &mut Parser, q: Request, saved: usize, key: Parsed) -> Step {
    let pos = match take(src, state, key.span.stop, TokenKind::Colon, Mode::Required) {
        Ok(span) => span.stop,
        Err(e) => return failed(e),
    };
    let head = Head {
        saved,
        context: q.context,
        key,
        pos,
    };
    Step::Call(
        Rule::Node(NodeRule::AssignmentExpression),
        q.fresh_assignment(pos),
        Frame::Types(TypeFrame::Attribute(head)),
    )
}

fn quoted(src: &[u8], state: &mut Parser, q: Request, saved: usize) -> Step {
    match export_string(src, state, q) {
        Ok(key) => colon(src, state, q, saved, key),
        Err(e) => failed(e),
    }
}

pub(super) fn start(src: &[u8], state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    match parse_identifier_or_keyword(src, state, q) {
        Ok(key) => colon(src, state, q, saved, key),
        Err(ParseError::Miss) => quoted(src, state, q, saved),
        Err(e) => failed(e),
    }
}

pub(super) fn finish(src: &[u8], state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(value)) => publish(
            state,
            Node {
                span: Span {
                    start: head.key.span.start,
                    stop: value.span.stop,
                },
                context: head.context,
                kind: Kind::ImportAttribute(head.key.id, value.id),
            },
        ),
        Err(StageError::Parse(ParseError::Miss)) => missing_expression(src, state, head.pos),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}
