use super::import_token::{self, Mode};
use super::{
    Frame, Reply, StatementFrame, Step, cursor, failed, missing_expression, pending, publish,
};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, NodeId, Parser, Request};
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::TokenKind;

#[derive(Clone, Copy)]
pub(super) struct Lead {
    pub(super) q: Request,
    pub(super) start: usize,
    pub(super) saved: usize,
}

#[derive(Clone, Copy)]
pub(super) enum Phase {
    Test,
    Then(NodeId),
    Else(NodeId, NodeId),
}

fn child(lead: Lead, phase: Phase) -> Step {
    let (target, context) = match phase {
        Phase::Test => (
            NodeRule::Expression,
            Context {
                allow_in: true,
                ..lead.q.context
            },
        ),
        Phase::Then(_) | Phase::Else(_, _) => (NodeRule::Statement, lead.q.context),
    };
    Step::Call(
        Rule::Node(target),
        Request { context, ..lead.q },
        Frame::Statements(StatementFrame::Branch(lead, phase)),
    )
}

pub(super) fn advance(lead: Lead, pos: usize) -> Lead {
    Lead {
        q: Request { pos, ..lead.q },
        ..lead
    }
}

fn opening(src: Input<'_, '_>, state: &mut Parser, lead: Lead) -> Step {
    match import_token::take(src, state, lead.q.pos, TokenKind::LeftParen, Mode::Required) {
        Ok(span) => child(advance(lead, span.stop), Phase::Test),
        Err(e) => failed(e),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let kw = match import_token::take(src, state, q.pos, TokenKind::KwIf, Mode::Word(q.context)) {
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

fn close(src: Input<'_, '_>, state: &mut Parser, lead: Lead, test: NodeId) -> Step {
    match import_token::take(
        src,
        state,
        lead.q.pos,
        TokenKind::RightParen,
        Mode::Required,
    ) {
        Ok(span) => child(advance(lead, span.stop), Phase::Then(test)),
        Err(e) => failed(e),
    }
}

fn emit(state: &mut Parser, lead: Lead, test: NodeId, yes: NodeId, no: Option<NodeId>) -> Step {
    publish(
        state,
        Node {
            span: Span {
                start: lead.start,
                stop: lead.q.pos,
            },
            context: lead.q.context,
            kind: Kind::IfStatement(test, yes, no),
        },
    )
}

fn alternative(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    test: NodeId,
    yes: NodeId,
) -> Step {
    let mode = Mode::Word(lead.q.context);
    match import_token::take(src, state, lead.q.pos, TokenKind::KwElse, mode) {
        Ok(span) => child(advance(lead, span.stop), Phase::Else(test, yes)),
        Err(ParseError::Miss) => emit(state, lead, test, yes, None),
        Err(e) => failed(e),
    }
}

pub(super) fn resume(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    phase: Phase,
    reply: Reply,
) -> Step {
    let value = match reply {
        Ok(value) => value,
        Err(StageError::Parse(ParseError::Miss)) => {
            return missing_expression(src, state, lead.q.pos);
        }
        Err(StageError::Pending(target)) => return pending(state, lead.saved, target),
        other => return Step::Done(other),
    };
    match phase {
        Phase::Test => match cursor::unpack(&value) {
            Some(item) => close(src, state, advance(lead, item.stop), item.node.id),
            None => Step::Done(Ok(value)),
        },
        Phase::Then(test) => {
            let Value::Node(item) = value else {
                return Step::Done(Ok(value));
            };
            alternative(src, state, advance(lead, item.span.stop), test, item.id)
        }
        Phase::Else(test, yes) => {
            let Value::Node(item) = value else {
                return Step::Done(Ok(value));
            };
            emit(
                state,
                advance(lead, item.span.stop),
                test,
                yes,
                Some(item.id),
            )
        }
    }
}
