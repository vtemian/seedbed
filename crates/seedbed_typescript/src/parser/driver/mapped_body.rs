use super::mapped::Opening;
use super::{Frame, Reply, Step, TypeFrame, cursor, failed, pending, publish, type_close};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Items, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::jump::read_checked_stop;
use crate::parser::reader::Input;
use crate::parser::rule::{ItemsRule, NodeRule, Rule};
use crate::parser::signed::read_optional_modifier;
use crate::text::Span;
use crate::token::TokenKind;
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Key {
    lead: Opening,
    parameter: NodeId,
}

pub(super) struct Body {
    key: Key,
    name: Option<NodeId>,
    question: Option<NodeId>,
}

pub(super) struct Tail {
    body: Body,
    ty: Option<NodeId>,
}

pub(super) fn remap(lead: Opening, n: Parsed) -> Step {
    let key = Key {
        lead,
        parameter: n.id,
    };
    let pos = n.span.stop;
    Step::Call(
        Rule::Node(NodeRule::Remap),
        Request { pos, ..lead.q },
        Frame::Types(Box::new(TypeFrame::MappedName(key, pos))),
    )
}

fn annotation(body: Body, pos: usize) -> Step {
    Step::Call(
        Rule::Node(NodeRule::Annotation),
        Request {
            pos,
            ..body.key.lead.q
        },
        Frame::Types(Box::new(TypeFrame::MappedAnnotation(body, pos))),
    )
}

fn marker(src: Input<'_, '_>, state: &mut Parser, body: Body, pos: usize) -> Step {
    let request = Request {
        pos,
        ..body.key.lead.q
    };
    match read_optional_modifier(src, state, request) {
        Ok((n, stop)) => annotation(
            Body {
                question: Some(n.id),
                ..body
            },
            stop,
        ),
        Err(ParseError::Miss) => annotation(body, pos),
        Err(e) => failed(e),
    }
}

fn bracket(
    src: Input<'_, '_>,
    state: &mut Parser,
    key: Key,
    name: Option<NodeId>,
    pos: usize,
) -> Step {
    let probe = key.lead.q.context.type_probe;
    let stop = match type_close::read(src, state, pos, TokenKind::RightBracket, probe) {
        Ok(stop) => stop,
        Err(e) => return failed(e),
    };
    let body = Body {
        key,
        name,
        question: None,
    };
    marker(src, state, body, stop)
}

pub(super) fn after_name(
    src: Input<'_, '_>,
    state: &mut Parser,
    key: Key,
    pos: usize,
    reply: Reply,
) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => bracket(src, state, key, Some(item.node.id), item.stop),
            None => Step::Done(Ok(value)),
        },
        Err(StageError::Parse(ParseError::Miss)) => bracket(src, state, key, None, pos),
        Err(StageError::Pending(target)) => pending(state, key.lead.saved, target),
        other => Step::Done(other),
    }
}

fn ending(src: Input<'_, '_>, state: &mut Parser, tail: Tail, pos: usize) -> Step {
    let q = tail.body.key.lead.q;
    let stop = match read_checked_stop(src, state, Request { pos, ..q }) {
        Ok(stop) => stop,
        Err(e) => return failed(e),
    };
    Step::Call(
        Rule::Items(ItemsRule::TypeMemberList),
        Request { pos: stop, ..q },
        Frame::Types(Box::new(TypeFrame::MappedMembers(tail))),
    )
}

pub(super) fn after_annotation(
    src: Input<'_, '_>,
    state: &mut Parser,
    body: Body,
    pos: usize,
    reply: Reply,
) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => ending(
                src,
                state,
                Tail {
                    body,
                    ty: Some(item.node.id),
                },
                item.stop,
            ),
            None => Step::Done(Ok(value)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            ending(src, state, Tail { body, ty: None }, pos)
        }
        Err(StageError::Pending(target)) => pending(state, body.key.lead.saved, target),
        other => Step::Done(other),
    }
}

fn close(src: Input<'_, '_>, state: &mut Parser, tail: &Tail, members: Items) -> Step {
    let body = &tail.body;
    let lead = body.key.lead;
    let context = lead.q.context;
    let stop = match type_close::read(
        src,
        state,
        members.span.stop,
        TokenKind::RightBrace,
        context.type_probe,
    ) {
        Ok(stop) => stop,
        Err(e) => return failed(e),
    };
    publish(
        state,
        Node {
            span: Span {
                start: lead.left.start,
                stop,
            },
            context,
            kind: Kind::MappedType {
                readonly: lead.readonly,
                parameter: body.key.parameter,
                name: body.name,
                question: body.question,
                ty: tail.ty,
                members,
            },
        },
    )
}

pub(super) fn after_members(
    src: Input<'_, '_>,
    state: &mut Parser,
    tail: &Tail,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Items(items)) => close(src, state, tail, items),
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: tail.body.key.lead.left.stop,
        }),
        Err(StageError::Pending(target)) => pending(state, tail.body.key.lead.saved, target),
        other => Step::Done(other),
    }
}
