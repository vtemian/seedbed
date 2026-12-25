use super::control::{self, Gate, Lead, Phase, advance, ask};
use super::import_token::{self, Mode};
use super::{Frame, Step, failed};
use crate::error::ParseError;
use crate::parser::full::{Kind, Node, NodeId, Parsed, Parser};
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::TokenKind;

pub(super) fn body(src: Input<'_, '_>, state: &Parser, lead: Lead, phase: Phase) -> Step {
    match control::check(src, state, lead.q.pos, Gate::Brace) {
        Ok(()) => ask(lead, NodeRule::Block, phase),
        Err(e) => failed(e),
    }
}

pub(super) fn last(src: Input<'_, '_>, state: &Parser, lead: Lead) -> Step {
    match control::check(src, state, lead.q.pos, Gate::Brace) {
        Ok(()) => Step::Call(
            Rule::Node(NodeRule::Block),
            lead.q,
            Frame::Cut(lead.saved, lead.q.pos),
        ),
        Err(e) => failed(e),
    }
}

pub(super) fn binding(src: Input<'_, '_>, state: &mut Parser, lead: Lead) -> Step {
    match import_token::take(src, state, lead.q.pos, TokenKind::LeftParen, Mode::Token) {
        Ok(span) => ask(
            advance(lead, span.stop),
            NodeRule::BindingName,
            Phase::CatchName,
        ),
        Err(ParseError::Miss) => body(src, state, lead, Phase::CatchBody(None)),
        Err(e) => failed(e),
    }
}

fn close(src: Input<'_, '_>, state: &mut Parser, lead: Lead, declaration: NodeId) -> Step {
    match import_token::take(
        src,
        state,
        lead.q.pos,
        TokenKind::RightParen,
        Mode::Required,
    ) {
        Ok(span) => body(
            src,
            state,
            advance(lead, span.stop),
            Phase::CatchBody(Some(declaration)),
        ),
        Err(e) => failed(e),
    }
}

pub(super) fn declaration(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    name: Parsed,
    tail: (Option<NodeId>, Option<NodeId>),
) -> Step {
    let node = Node {
        span: Span {
            start: name.span.start,
            stop: lead.q.pos,
        },
        context: lead.q.context,
        kind: Kind::VariableDeclaration {
            name: name.id,
            bang: None,
            ty: tail.0,
            init: tail.1,
        },
    };
    match state.push(node) {
        Ok(decl) => close(src, state, lead, decl.id),
        Err(e) => failed(e),
    }
}

pub(super) fn after_catch(
    src: Input<'_, '_>,
    state: &Parser,
    lead: Lead,
    block: NodeId,
    caught: Option<NodeId>,
) -> Step {
    match control::check(src, state, lead.q.pos, Gate::Handler(caught.is_some())) {
        Ok(()) => ask(
            lead,
            NodeRule::FinallyClause,
            Phase::TryFinal(block, caught),
        ),
        Err(e) => failed(e),
    }
}
