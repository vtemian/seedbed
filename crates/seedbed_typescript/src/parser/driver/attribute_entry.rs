use super::import_token::{Mode, take};
use super::{Frame, Reply, Step, TypeFrame, cursor, failed, missing_expression, pending};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::keyword_head::read_identifier_or_keyword;
use crate::parser::named::read_export_string;
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::TokenKind;
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Head {
    saved: usize,
    context: Context,
    key: Parsed,
    pos: usize,
}

fn colon(src: Input<'_, '_>, state: &mut Parser, q: Request, saved: usize, key: Parsed) -> Step {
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
        Frame::Types(Box::new(TypeFrame::Attribute(head))),
    )
}

fn quoted(src: Input<'_, '_>, state: &mut Parser, q: Request, saved: usize) -> Step {
    match read_export_string(src, state, q) {
        Ok(key) => colon(src, state, q, saved, key),
        Err(e) => failed(e),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    match read_identifier_or_keyword(src, state, q) {
        Ok(key) => colon(src, state, q, saved, key),
        Err(ParseError::Miss) => quoted(src, state, q, saved),
        Err(e) => failed(e),
    }
}

pub(super) fn finish(src: Input<'_, '_>, state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(value) => {
            let Some(item) = cursor::unpack(&value) else {
                return Step::Done(Ok(value));
            };
            cursor::publish(
                state,
                Node {
                    span: Span {
                        start: head.key.span.start,
                        stop: item.node.span.stop,
                    },
                    context: head.context,
                    kind: Kind::ImportAttribute(head.key.id, item.node.id),
                },
                item.stop,
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => missing_expression(src, state, head.pos),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}
