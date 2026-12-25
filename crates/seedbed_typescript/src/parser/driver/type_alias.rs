use super::type_declaration::{self, Lead};
use super::{Frame, Reply, Step, TypeFrame, cursor, failed, pending, publish, type_close};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Items, Kind, Node, NodeId, Parser, Request};
use crate::parser::jump::read_checked_stop;
use crate::parser::reader::Input;
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::text::Span;
use crate::token::TokenKind;
use alloc::boxed::Box;

pub(super) struct Tail {
    lead: Lead,
    params: Option<Items>,
    pos: usize,
}

pub(super) enum Phase {
    Parameters(Lead),
    Body(Tail),
}

fn finish(src: Input<'_, '_>, state: &mut Parser, tail: Tail, body: NodeId, pos: usize) -> Step {
    let q = Request { pos, ..tail.lead.q };
    let stop = match read_checked_stop(src, state, q) {
        Ok(end) => end,
        Err(e) => return failed(e),
    };
    publish(
        state,
        Node {
            span: Span {
                start: tail.lead.start,
                stop,
            },
            context: q.context,
            kind: Kind::TypeAliasDeclaration(tail.lead.ident, tail.params, body),
        },
    )
}

fn after_body(src: Input<'_, '_>, state: &mut Parser, tail: Tail, reply: Reply) -> Step {
    match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(item) => finish(src, state, tail, item.node.id, item.stop),
            None => Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            failed(ParseError::SyntaxError { offset: tail.pos })
        }
        Err(StageError::Pending(target)) => pending(state, tail.lead.saved, target),
        other => Step::Done(other),
    }
}

fn equal(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    params: Option<Items>,
    pos: usize,
) -> Step {
    let end = match type_close::required(src, state, pos, TokenKind::Equal) {
        Ok(end) => end,
        Err(e) => return failed(e),
    };
    Step::Call(
        Rule::Node(NodeRule::TypeAliasBody),
        Request { pos: end, ..lead.q },
        Frame::Types(Box::new(TypeFrame::Alias(Phase::Body(Tail {
            lead,
            params,
            pos: end,
        })))),
    )
}

fn after_parameters(src: Input<'_, '_>, state: &mut Parser, lead: Lead, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(span, params)) => equal(src, state, lead, Some(params), span.stop),
        Err(StageError::Parse(ParseError::Miss)) => {
            let pos = lead.pos;
            equal(src, state, lead, None, pos)
        }
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, phase: Phase, reply: Reply) -> Step {
    match phase {
        Phase::Parameters(lead) => after_parameters(src, state, lead, reply),
        Phase::Body(tail) => after_body(src, state, tail, reply),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    match type_declaration::head(src, state, q, TokenKind::KwType) {
        Ok(lead) => Step::Call(
            Rule::Delimited(DelimitedRule::TypeParameters),
            Request { pos: lead.pos, ..q },
            Frame::Types(Box::new(TypeFrame::Alias(Phase::Parameters(lead)))),
        ),
        Err(e) => failed(e),
    }
}
