use super::import_token::{Mode, take};
use super::{Frame, Reply, Step, TypeFrame, failed, pending, publish, type_query};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Items, Kind, Node, NodeId, Parser, Request};
use crate::parser::keyword_head::property_or_eof;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{DelimitedRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Head {
    pub(super) saved: usize,
    pub(super) q: Request,
    pub(super) start: usize,
    pub(super) arg: NodeId,
    pub(super) attrs: Option<NodeId>,
}

fn finish(
    state: &mut Parser,
    head: Head,
    name: Option<NodeId>,
    stop: usize,
    args: Option<Items>,
) -> Step {
    publish(
        state,
        Node {
            span: Span {
                start: head.start,
                stop,
            },
            context: head.q.context,
            kind: Kind::ImportType {
                argument: head.arg,
                attributes: head.attrs,
                qualifier: name,
                arguments: args,
            },
        },
    )
}

pub(super) fn after_arguments(
    state: &mut Parser,
    head: Head,
    name: Option<NodeId>,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Delimited(span, args)) => finish(state, head, name, span.stop, Some(args)),
        Err(StageError::Parse(ParseError::Miss)) => finish(state, head, name, head.q.pos, None),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

fn arguments(src: Input<'_, '_>, state: &mut Parser, head: Head, name: Option<NodeId>) -> Step {
    let next = match scan(src, head.q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if next.preceding_line_break() {
        return finish(state, head, name, head.q.pos, None);
    }
    Step::Call(
        Rule::Delimited(DelimitedRule::TypeArguments),
        head.q,
        Frame::Types(Box::new(TypeFrame::ImportArguments(head, name))),
    )
}

fn qualifier(src: Input<'_, '_>, state: &mut Parser, head: Head, pos: usize) -> Step {
    let t = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if !property_or_eof(t.kind) {
        return failed(ParseError::SyntaxError {
            offset: t.span.start,
        });
    }
    let child = Request { pos, ..head.q };
    match type_query::required(src, state, child) {
        Ok((name, stop)) => {
            let q = Request { pos: stop, ..child };
            arguments(src, state, Head { q, ..head }, Some(name.id))
        }
        Err(e) => failed(e),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    match take(src, state, head.q.pos, TokenKind::Dot, Mode::Token) {
        Ok(span) => qualifier(src, state, head, span.stop),
        Err(ParseError::Miss) => arguments(src, state, head, None),
        Err(e) => failed(e),
    }
}
