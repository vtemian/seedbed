use super::control::{self, Gate, Lead, Phase, advance, ask};
use super::import_token::{self, Mode};
use super::{Frame, Reply, StatementFrame, Step, failed, pending};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Items, Kind, NodeId, Parser};
use crate::parser::reader::Input;
use crate::parser::rule::{ItemsRule, NodeRule, Rule};
use crate::token::TokenKind;

pub(super) fn opening(src: Input<'_, '_>, state: &mut Parser, lead: Lead) -> Step {
    match import_token::take(src, state, lead.q.pos, TokenKind::LeftParen, Mode::Required) {
        Ok(span) => ask(
            advance(lead, span.stop),
            NodeRule::Expression,
            Phase::SwitchTest,
        ),
        Err(e) => failed(e),
    }
}

fn body(src: Input<'_, '_>, state: &Parser, lead: Lead, test: NodeId) -> Step {
    match control::check(src, state, lead.q.pos, Gate::Brace) {
        Ok(()) => ask(lead, NodeRule::CaseBlock, Phase::SwitchBody(test)),
        Err(e) => failed(e),
    }
}

pub(super) fn close(src: Input<'_, '_>, state: &mut Parser, lead: Lead, test: NodeId) -> Step {
    match import_token::take(
        src,
        state,
        lead.q.pos,
        TokenKind::RightParen,
        Mode::Required,
    ) {
        Ok(span) => body(src, state, advance(lead, span.stop), test),
        Err(e) => failed(e),
    }
}

pub(super) fn colon(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    test: Option<NodeId>,
) -> Step {
    match import_token::take(src, state, lead.q.pos, TokenKind::Colon, Mode::Required) {
        Ok(span) => {
            let next = advance(lead, span.stop);
            Step::Call(
                Rule::Items(ItemsRule::StatementList),
                next.q,
                Frame::Statements(StatementFrame::Clause(next, test)),
            )
        }
        Err(e) => failed(e),
    }
}

fn finish(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    test: Option<NodeId>,
    items: Items,
) -> Step {
    if let Err(e) = control::check(src, state, items.span.stop, Gate::End) {
        return failed(e);
    }
    let next = advance(lead, items.span.stop);
    let kind = match test {
        Some(id) => Kind::CaseClause(id, items),
        None => Kind::DefaultClause(items),
    };
    control::emit(state, next, kind)
}

pub(super) fn after_list(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    test: Option<NodeId>,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Items(items)) => finish(src, state, lead, test, items),
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        Err(StageError::Parse(ParseError::Miss)) => control::decline(state, lead.saved),
        other => Step::Done(other),
    }
}
