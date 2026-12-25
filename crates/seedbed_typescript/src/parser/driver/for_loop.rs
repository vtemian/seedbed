use super::branch::{Lead, advance};
use super::import_token::{self, Mode};
use super::{
    Frame, Reply, StatementFrame, Step, cursor, failed, loops, missing_expression, pending,
};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Kind, NodeId, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Tail {
    Classic(Option<NodeId>, Option<NodeId>, Option<NodeId>),
    Keys(NodeId, NodeId),
    Values(Option<Span>, NodeId, NodeId),
}

#[derive(Clone, Copy)]
pub(super) enum Phase {
    Initial(Option<Span>),
    Test(Option<NodeId>),
    Update(Option<NodeId>, Option<NodeId>),
    Keys(NodeId),
    Values(Option<Span>, NodeId),
    Body(Tail),
}

fn child(lead: Lead, phase: Phase) -> Step {
    let mut q = lead.q;
    let target = match phase {
        Phase::Initial(_) => NodeRule::ForInit,
        Phase::Test(_) | Phase::Update(..) | Phase::Keys(_) => {
            q.context.allow_in = true;
            NodeRule::Expression
        }
        Phase::Values(..) => {
            q.context.allow_in = true;
            q = q.fresh_assignment(q.pos);
            NodeRule::AssignmentExpression
        }
        Phase::Body(_) => NodeRule::Statement,
    };
    Step::Call(
        Rule::Node(target),
        q,
        Frame::Statements(StatementFrame::For(lead, phase)),
    )
}

fn opening(src: Input<'_, '_>, state: &mut Parser, lead: Lead, modifier: Option<Span>) -> Step {
    match import_token::take(src, state, lead.q.pos, TokenKind::LeftParen, Mode::Required) {
        Ok(span) => child(advance(lead, span.stop), Phase::Initial(modifier)),
        Err(e) => failed(e),
    }
}

fn modifier(src: Input<'_, '_>, state: &mut Parser, lead: Lead) -> Step {
    let mode = Mode::Word(lead.q.context);
    match import_token::take(src, state, lead.q.pos, TokenKind::KwAwait, mode) {
        Ok(span) => opening(src, state, advance(lead, span.stop), Some(span)),
        Err(ParseError::Miss) => opening(src, state, lead, None),
        Err(e) => failed(e),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let kw = match import_token::take(src, state, q.pos, TokenKind::KwFor, Mode::Word(q.context)) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let lead = Lead {
        q: Request { pos: kw.stop, ..q },
        start: kw.start,
        saved,
    };
    modifier(src, state, lead)
}

fn advance_part(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    token: (TokenKind, Mode),
    phase: Phase,
) -> Step {
    match import_token::take(src, state, lead.q.pos, token.0, token.1) {
        Ok(span) => child(advance(lead, span.stop), phase),
        Err(e) => failed(e),
    }
}

fn part(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    modifier: Option<Span>,
    init: Option<NodeId>,
) -> Step {
    let boundary = match scan(src, lead.q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if modifier.is_none() && boundary.kind == TokenKind::Semicolon {
        return advance_part(
            src,
            state,
            lead,
            (TokenKind::Semicolon, Mode::Required),
            Phase::Test(init),
        );
    }
    if let Some(id) = init {
        let mode = Mode::RequiredWord(lead.q.context);
        if modifier.is_none() && boundary.kind == TokenKind::KwIn {
            return advance_part(src, state, lead, (TokenKind::KwIn, mode), Phase::Keys(id));
        }
        if boundary.kind == TokenKind::KwOf {
            return advance_part(
                src,
                state,
                lead,
                (TokenKind::KwOf, mode),
                Phase::Values(modifier, id),
            );
        }
    }
    failed(ParseError::SyntaxError {
        offset: boundary.span.start,
    })
}

fn second(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    init: Option<NodeId>,
    test: Option<NodeId>,
) -> Step {
    advance_part(
        src,
        state,
        lead,
        (TokenKind::Semicolon, Mode::Required),
        Phase::Update(init, test),
    )
}

fn close(src: Input<'_, '_>, state: &mut Parser, lead: Lead, tail: Tail) -> Step {
    advance_part(
        src,
        state,
        lead,
        (TokenKind::RightParen, Mode::Required),
        Phase::Body(tail),
    )
}

fn emit(state: &mut Parser, lead: Lead, tail: Tail, body: NodeId) -> Step {
    let kind = match tail {
        Tail::Classic(init, test, update) => Kind::ForStatement(init, test, update, body),
        Tail::Keys(init, expr) => Kind::ForInStatement(init, expr, body),
        Tail::Values(modifier, init, expr) => Kind::ForOfStatement(modifier, init, expr, body),
    };
    loops::emit(state, lead, kind)
}

fn absent(src: Input<'_, '_>, state: &mut Parser, lead: Lead, phase: Phase) -> Step {
    match phase {
        Phase::Initial(modifier) => part(src, state, lead, modifier, None),
        Phase::Test(init) => second(src, state, lead, init, None),
        Phase::Update(init, test) => close(src, state, lead, Tail::Classic(init, test, None)),
        Phase::Keys(_) | Phase::Values(..) | Phase::Body(_) => {
            missing_expression(src, state, lead.q.pos)
        }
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
        Err(StageError::Parse(ParseError::Miss)) => return absent(src, state, lead, phase),
        Err(StageError::Pending(target)) => return pending(state, lead.saved, target),
        other => return Step::Done(other),
    };
    let Some(item) = cursor::unpack(&value) else {
        return Step::Done(Ok(value));
    };
    let lead = advance(lead, item.stop);
    let id = item.node.id;
    match phase {
        Phase::Initial(modifier) => part(src, state, lead, modifier, Some(id)),
        Phase::Test(init) => second(src, state, lead, init, Some(id)),
        Phase::Update(init, test) => close(src, state, lead, Tail::Classic(init, test, Some(id))),
        Phase::Keys(init) => close(src, state, lead, Tail::Keys(init, id)),
        Phase::Values(modifier, init) => close(src, state, lead, Tail::Values(modifier, init, id)),
        Phase::Body(tail) => emit(state, lead, tail, id),
    }
}
