use super::import_token::{self, Mode};
use super::{Frame, JsxFrame, Reply, Step, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Items, Kind, Node, NodeId, Parser, Request};
use crate::parser::jsx_delimiter::entry_goal;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Lead {
    saved: usize,
    start: usize,
    q: Request,
}

pub(super) struct Head {
    lead: Lead,
    name: NodeId,
    types: Option<Items>,
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let left = match scan(src, q.pos, entry_goal(q.context.jsx_entry), state.mode) {
        Ok(t) if t.kind == TokenKind::Less => t,
        Ok(_) => return failed(ParseError::Miss),
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let span = left.span;
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    let lead = Lead {
        saved,
        start: span.start,
        q,
    };
    Step::Call(
        Rule::Node(NodeRule::JsxTagName),
        Request {
            pos: span.stop,
            ..q
        },
        Frame::Jsx(Box::new(JsxFrame::TagName(lead))),
    )
}

fn attrs(lead: Lead, name: NodeId, types: Option<Items>, pos: usize) -> Step {
    Step::Call(
        Rule::Node(NodeRule::JsxAttributes),
        Request { pos, ..lead.q },
        Frame::Jsx(Box::new(JsxFrame::Attributes(Head { lead, name, types }))),
    )
}

fn decline(state: &mut Parser, saved: usize) -> Step {
    state.log.rewind(saved);
    failed(ParseError::Miss)
}

pub(super) fn after_name(src: Input<'_, '_>, state: &mut Parser, lead: Lead, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(name)) => {
            let pos = name.span.stop;
            match scan(src, pos, Goal::Normal, state.mode) {
                Err(e) => failed(ParseError::Lexical(e)),
                Ok(t) if t.kind == TokenKind::Less => Step::Call(
                    Rule::Delimited(DelimitedRule::TypeArguments),
                    Request { pos, ..lead.q },
                    Frame::Jsx(Box::new(JsxFrame::TypeArguments(lead, name))),
                ),
                Ok(_) => attrs(lead, name.id, None, pos),
            }
        }
        Err(StageError::Parse(ParseError::Miss)) => decline(state, lead.saved),
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn after_types(
    state: &mut Parser,
    lead: Lead,
    name: crate::parser::full::Parsed,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Delimited(span, xs)) => attrs(lead, name.id, Some(xs), span.stop),
        Err(StageError::Parse(ParseError::Miss)) => attrs(lead, name.id, None, name.span.stop),
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

fn end(src: Input<'_, '_>, state: &mut Parser, pos: usize) -> Result<(bool, usize), ParseError> {
    let first = match scan(src, pos, Goal::JsxTag, state.mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if first.kind == TokenKind::Greater {
        let stop = first.span.stop;
        state.log.push(first)?;
        return Ok((false, stop));
    }
    let slash = import_token::take(src, state, pos, TokenKind::Slash, Mode::Required)?;
    let last = match scan(src, slash.stop, Goal::JsxTag, state.mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if last.kind != TokenKind::Greater {
        return Err(ParseError::SyntaxError {
            offset: last.span.start,
        });
    }
    let stop = last.span.stop;
    state.log.push(last)?;
    Ok((true, stop))
}

pub(super) fn after_attributes(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(id)) => {
            let (closed, stop) = match end(src, state, id.span.stop) {
                Ok(pair) => pair,
                Err(e) => return failed(e),
            };
            publish(
                state,
                Node {
                    span: Span {
                        start: head.lead.start,
                        stop,
                    },
                    context: head.lead.q.context,
                    kind: if closed {
                        Kind::JsxSelfClosingElement(head.name, head.types, id.id)
                    } else {
                        Kind::JsxOpeningElement(head.name, head.types, id.id)
                    },
                },
            )
        }
        Err(StageError::Pending(target)) => pending(state, head.lead.saved, target),
        Err(StageError::Parse(ParseError::Miss)) => decline(state, head.lead.saved),
        other => Step::Done(other),
    }
}
