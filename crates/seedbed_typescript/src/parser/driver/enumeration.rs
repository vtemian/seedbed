use super::list::{self, Head};
use super::{
    Frame, Reply, Step, TypeFrame, cursor, failed, pending, publish, type_close, type_declaration,
};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::TokenKind;
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Key {
    saved: usize,
    context: Context,
    parsed: Parsed,
}

pub(super) enum Phase {
    Key(Request, usize),
    Value(Key),
    Member(NodeId, Head),
}

pub(super) fn named(state: &Parser, q: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::PropertyName),
        q,
        Frame::Types(Box::new(TypeFrame::Enumeration(Phase::Key(
            q,
            state.log.checkpoint(),
        )))),
    )
}

fn after_key(q: Request, saved: usize, reply: Reply) -> Step {
    let Ok(Value::Node(parsed)) = reply else {
        return Step::Done(reply);
    };
    let child = Request {
        pos: parsed.span.stop,
        depth: q.depth,
        context: Context {
            allow_in: true,
            ..q.context
        },
    };
    let key = Key {
        saved,
        context: q.context,
        parsed,
    };
    Step::Call(
        Rule::Node(NodeRule::Initializer),
        child,
        Frame::Types(Box::new(TypeFrame::Enumeration(Phase::Value(key)))),
    )
}

fn emit(state: &mut Parser, key: Key, value: Option<NodeId>, stop: usize) -> Step {
    publish(
        state,
        Node {
            span: Span {
                start: key.parsed.span.start,
                stop,
            },
            context: key.context,
            kind: Kind::EnumMember(key.parsed.id, value),
        },
    )
}

fn after_value(state: &mut Parser, key: Key, reply: Reply) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => emit(state, key, Some(item.node.id), item.stop),
            None => Step::Done(Ok(value)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            let stop = key.parsed.span.stop;
            emit(state, key, None, stop)
        }
        Err(StageError::Pending(target)) => pending(state, key.saved, target),
        other => Step::Done(other),
    }
}

fn next(ident: NodeId, head: Head) -> Step {
    let child = Request {
        pos: head.items.span.stop,
        depth: head.depth,
        context: Context {
            yield_context: false,
            await_context: false,
            ..head.context
        },
    };
    Step::Call(
        Rule::Node(NodeRule::EnumMember),
        child,
        Frame::Types(Box::new(TypeFrame::Enumeration(Phase::Member(ident, head)))),
    )
}

fn close(src: Input<'_, '_>, state: &mut Parser, ident: NodeId, head: Head) -> Step {
    let pos = head.items.span.stop;
    let stop = match type_close::required(src, state, pos, TokenKind::RightBrace) {
        Ok(end) => end,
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
            kind: Kind::EnumDeclaration(ident, head.items),
        },
    )
}

fn after_member(
    src: Input<'_, '_>,
    state: &mut Parser,
    ident: NodeId,
    head: Head,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(item)) => {
            let after = match list::comma_at(src, state, head, item, item.span.stop) {
                Ok(updated) => updated,
                Err(e) => return failed(e),
            };
            if after.items.trailing_comma {
                next(ident, after)
            } else {
                close(src, state, ident, after)
            }
        }
        Err(StageError::Parse(ParseError::Miss)) => close(src, state, ident, head),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, phase: Phase, reply: Reply) -> Step {
    match phase {
        Phase::Key(q, saved) => after_key(q, saved, reply),
        Phase::Value(key) => after_value(state, key, reply),
        Phase::Member(ident, head) => after_member(src, state, ident, head, reply),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let lead = match type_declaration::head(src, state, q, TokenKind::KwEnum) {
        Ok(lead) => lead,
        Err(e) => return failed(e),
    };
    let stop = match type_close::required(src, state, lead.pos, TokenKind::LeftBrace) {
        Ok(end) => end,
        Err(e) => return failed(e),
    };
    let span = Span {
        start: lead.start,
        stop,
    };
    next(lead.ident, list::begin(lead.saved, q, span))
}
