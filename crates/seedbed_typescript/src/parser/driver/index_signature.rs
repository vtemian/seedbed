use super::signature;
use super::{Frame, Reply, SignatureFrame, Step, arrow_probe, cursor, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Items, Kind, Node, NodeId, Parser, Request};
use crate::parser::modifier::modifier_kind;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};
use alloc::boxed::Box;

pub(super) struct Lead {
    q: Request,
    saved: usize,
}

pub(super) struct Tail {
    lead: Lead,
    span: Span,
    parameters: Items,
}

fn delimiter(kind: TokenKind) -> bool {
    kind == TokenKind::Colon || kind == TokenKind::Comma
}

fn mark(src: Input<'_, '_>, mode: Mode, item: &Token) -> bool {
    if delimiter(item.kind) {
        return true;
    }
    if item.kind != TokenKind::Question {
        return false;
    }
    match scan(src, item.span.stop, Goal::Normal, mode) {
        Ok(next) => delimiter(next.kind) || next.kind == TokenKind::RightBracket,
        Err(_) => false,
    }
}

fn following(src: Input<'_, '_>, mode: Mode, ctx: Context, modified: bool, pos: usize) -> bool {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => (modified && arrow_probe::name(ctx, t.kind)) || mark(src, mode, &t),
        Err(_) => false,
    }
}

fn first(src: Input<'_, '_>, mode: Mode, ctx: Context, pos: usize) -> bool {
    let Ok(t) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    if t.kind == TokenKind::Ellipsis || t.kind == TokenKind::RightBracket {
        return true;
    }
    let modified = modifier_kind(t.kind);
    (modified || arrow_probe::name(ctx, t.kind)) && following(src, mode, ctx, modified, t.span.stop)
}

fn ahead(src: Input<'_, '_>, mode: Mode, q: Request) -> bool {
    match scan(src, q.pos, Goal::Normal, mode) {
        Ok(t) => t.kind == TokenKind::LeftBracket && first(src, mode, q.context, t.span.stop),
        Err(_) => false,
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &Parser, q: Request) -> Step {
    if !ahead(src, state.mode, q) {
        return failed(ParseError::Miss);
    }
    let lead = Lead {
        q,
        saved: state.log.checkpoint(),
    };
    Step::Call(
        Rule::Delimited(DelimitedRule::IndexParameters),
        q,
        Frame::Signatures(Box::new(SignatureFrame::IndexParameters(lead))),
    )
}

pub(super) fn after_parameters(state: &mut Parser, lead: Lead, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(span, parameters)) => {
            let child = Request {
                pos: span.stop,
                ..lead.q
            };
            let tail = Tail {
                lead,
                span,
                parameters,
            };
            Step::Call(
                Rule::Node(NodeRule::Annotation),
                child,
                Frame::Signatures(Box::new(SignatureFrame::IndexAnnotation(tail))),
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => {
            failed(ParseError::SyntaxError { offset: lead.q.pos })
        }
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

fn finish(
    src: Input<'_, '_>,
    state: &mut Parser,
    tail: Tail,
    ty: Option<NodeId>,
    pos: usize,
) -> Step {
    let q = Request { pos, ..tail.lead.q };
    let stop = match signature::stop(src, state, q) {
        Ok(stop) => stop,
        Err(e) => return failed(e),
    };
    publish(
        state,
        Node {
            span: Span {
                start: tail.span.start,
                stop,
            },
            context: q.context,
            kind: Kind::IndexSignature(tail.parameters, ty),
        },
    )
}

pub(super) fn after_annotation(
    src: Input<'_, '_>,
    state: &mut Parser,
    tail: Tail,
    reply: Reply,
) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => finish(src, state, tail, Some(item.node.id), item.stop),
            None => Step::Done(Ok(value)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            let pos = tail.span.stop;
            finish(src, state, tail, None, pos)
        }
        Err(StageError::Pending(target)) => pending(state, tail.lead.saved, target),
        other => Step::Done(other),
    }
}
