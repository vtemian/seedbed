use super::branch::{Lead, advance};
use super::import_token::{self, Mode};
use super::{
    Frame, Reply, StatementFrame, Step, cursor, failed, missing_expression, paren_arrow, pending,
    publish,
};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, NodeId, Parser, Request};
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::TokenKind;

fn reject(src: Input<'_, '_>, state: &mut Parser, lead: Lead, err: StageError) -> Step {
    match err {
        StageError::Parse(ParseError::Miss) => missing_expression(src, state, lead.q.pos),
        StageError::Pending(target) => pending(state, lead.saved, target),
        StageError::Parse(_) => Step::Done(Err(err)),
    }
}

fn body(lead: Lead, head: NodeId, scoped: bool) -> Step {
    let context = if scoped {
        Context {
            in_with_statement: true,
            ..lead.q.context
        }
    } else {
        lead.q.context
    };
    Step::Call(
        Rule::Node(NodeRule::Statement),
        Request { context, ..lead.q },
        Frame::Statements(StatementFrame::ScopedBody(lead, head, scoped)),
    )
}

pub(super) fn finish(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    head: (NodeId, bool),
    reply: Reply,
) -> Step {
    let value = match reply {
        Ok(value) => value,
        Err(err) => return reject(src, state, lead, err),
    };
    let Value::Node(item) = value else {
        return Step::Done(Ok(value));
    };
    let kind = if head.1 {
        Kind::WithStatement(head.0, item.id)
    } else {
        Kind::LabeledStatement(head.0, item.id)
    };
    publish(
        state,
        Node {
            span: Span {
                start: lead.start,
                stop: item.span.stop,
            },
            context: lead.q.context,
            kind,
        },
    )
}

pub(super) fn label(state: &Parser, q: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::LabelIdentifier),
        q,
        Frame::Statements(StatementFrame::Label(q, state.log.checkpoint())),
    )
}

pub(super) fn after_label(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    saved: usize,
    reply: Reply,
) -> Step {
    let Ok(Value::Node(item)) = reply else {
        return Step::Done(reply);
    };
    let pos = match import_token::take(src, state, item.span.stop, TokenKind::Colon, Mode::Token) {
        Ok(span) => span.stop,
        Err(ParseError::Miss) => return paren_arrow::rollback(state, saved),
        Err(e) => return failed(e),
    };
    let lead = Lead {
        q: Request { pos, ..q },
        start: item.span.start,
        saved,
    };
    body(lead, item.id, false)
}

fn test(lead: Lead) -> Step {
    let child = Request {
        context: Context {
            allow_in: true,
            ..lead.q.context
        },
        ..lead.q
    };
    Step::Call(
        Rule::Node(NodeRule::Expression),
        child,
        Frame::Statements(StatementFrame::WithTest(lead)),
    )
}

fn opening(src: Input<'_, '_>, state: &mut Parser, lead: Lead) -> Step {
    match import_token::take(src, state, lead.q.pos, TokenKind::LeftParen, Mode::Required) {
        Ok(span) => test(advance(lead, span.stop)),
        Err(e) => failed(e),
    }
}

pub(super) fn with_start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let kw = match import_token::take(src, state, q.pos, TokenKind::KwWith, Mode::Word(q.context)) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let lead = Lead {
        q: Request { pos: kw.stop, ..q },
        start: kw.start,
        saved,
    };
    opening(src, state, lead)
}

fn close(src: Input<'_, '_>, state: &mut Parser, lead: Lead, head: NodeId) -> Step {
    match import_token::take(
        src,
        state,
        lead.q.pos,
        TokenKind::RightParen,
        Mode::Required,
    ) {
        Ok(span) => body(advance(lead, span.stop), head, true),
        Err(e) => failed(e),
    }
}

pub(super) fn after_test(src: Input<'_, '_>, state: &mut Parser, lead: Lead, reply: Reply) -> Step {
    let value = match reply {
        Ok(value) => value,
        Err(err) => return reject(src, state, lead, err),
    };
    match cursor::unpack(&value) {
        Some(item) => close(src, state, advance(lead, item.stop), item.node.id),
        None => Step::Done(Ok(value)),
    }
}
