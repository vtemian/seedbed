use super::{
    Frame, Reply, SignatureFrame, Step, cursor, failed, object_marks, paren_arrow, pending, publish,
};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Items, Kind, Node, ObjectField, Parsed, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};
use alloc::boxed::Box;

pub(super) struct Lead {
    q: Request,
    saved: usize,
    start: usize,
    mods: Option<Items>,
    before: usize,
}

pub(super) struct Head {
    q: Request,
    saved: usize,
    start: usize,
    mods: Option<Items>,
    field: ObjectField,
    equal: Option<Span>,
}

pub(super) fn start(
    state: &Parser,
    q: Request,
    saved: usize,
    start: usize,
    mods: Option<Items>,
) -> Step {
    let lead = Lead {
        q,
        saved,
        start,
        mods,
        before: state.log.checkpoint(),
    };
    Step::Call(
        Rule::Node(NodeRule::IdentifierReference),
        q,
        Frame::Signatures(Box::new(SignatureFrame::FieldKey(lead, true))),
    )
}

fn named(state: &mut Parser, lead: Lead) -> Step {
    state.log.rewind(lead.before);
    Step::Call(
        Rule::Node(NodeRule::PropertyName),
        lead.q,
        Frame::Signatures(Box::new(SignatureFrame::FieldKey(lead, false))),
    )
}

fn operand(
    state: &mut Parser,
    lead: Lead,
    field: ObjectField,
    marker: Token,
    equal: Option<Span>,
) -> Step {
    let q = Request {
        pos: marker.span.stop,
        ..lead.q
    };
    let head = Head {
        q,
        saved: lead.saved,
        start: lead.start,
        mods: lead.mods,
        field,
        equal,
    };
    let mut inner = q;
    inner.context.allow_in = true;
    inner.context.allow_arrow_return = true;
    if let Err(e) = state.log.push(marker) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::AssignmentExpression),
        inner,
        Frame::Signatures(Box::new(SignatureFrame::FieldValue(head))),
    )
}

fn finish_key(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    short: bool,
    key: Parsed,
) -> Step {
    let marks = match object_marks::read(src, state, key.span.stop, true) {
        Ok(marks) => marks,
        Err(e) => return failed(e),
    };
    let t = match scan(src, marks.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if short && t.kind == TokenKind::Colon {
        return named(state, lead);
    }
    let field = ObjectField {
        name: key.id,
        question: marks.question,
        bang: marks.bang,
    };
    if !short {
        if t.kind != TokenKind::Colon {
            return failed(ParseError::SyntaxError { offset: marks.pos });
        }
        return operand(state, lead, field, t, None);
    }
    if t.kind == TokenKind::Equal {
        let span = t.span;
        return operand(state, lead, field, t, Some(span));
    }
    publish(
        state,
        Node {
            span: Span {
                start: lead.start,
                stop: marks.pos,
            },
            context: lead.q.context,
            kind: Kind::ShorthandPropertyAssignment(lead.mods, field, None, None),
        },
    )
}

pub(super) fn after_key(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    short: bool,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(n)) => finish_key(src, state, lead, short, n),
        Err(StageError::Parse(ParseError::Miss)) => {
            if short {
                named(state, lead)
            } else {
                paren_arrow::rollback(state, lead.saved)
            }
        }
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

fn build(state: &mut Parser, head: Head, value: cursor::Read) -> Step {
    let n = value.node;
    let (kind, stop) = match head.equal {
        Some(span) => (
            Kind::ShorthandPropertyAssignment(head.mods, head.field, Some(span), Some(n.id)),
            value.stop,
        ),
        None => (
            Kind::PropertyAssignment(head.mods, head.field, n.id),
            n.span.stop,
        ),
    };
    cursor::publish(
        state,
        Node {
            span: Span {
                start: head.start,
                stop,
            },
            context: head.q.context,
            kind,
        },
        value.stop,
    )
}

pub(super) fn after_value(state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(v) => match cursor::unpack(&v) {
            Some(item) => build(state, head, item),
            None => Step::Done(Ok(v)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            failed(ParseError::SyntaxError { offset: head.q.pos })
        }
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}
