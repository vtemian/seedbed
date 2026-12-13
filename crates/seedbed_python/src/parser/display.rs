use super::action::finish;
use super::expression::{parse_expression, parse_named_expression};
use super::{Parser, Step, at, descend, no_match, not_yet};
use crate::error::ParseError;
use crate::token::TokenKind;
use crate::tree::{Expr, NodeId, NodeKind};

pub(super) fn parse_slice(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = slice_range(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_named_expression(source, state, pos, budget)
}

fn optional_expression(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Result<(Option<NodeId>, usize), ParseError> {
    let found = parse_expression(source, state, pos, budget)?;
    match found {
        Some(hit) => Ok((Some(hit.value), hit.end)),
        None => Ok((None, pos)),
    }
}

fn slice_range(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let (lower, after_lower) = optional_expression(source, state, pos, budget)?;
    if !at(state, after_lower, TokenKind::Colon) {
        return no_match();
    }
    let (upper, after_upper) = optional_expression(source, state, after_lower + 1, budget)?;
    let (step, end) = slice_step(source, state, after_upper, budget)?;
    let kind = NodeKind::Expr(Expr::Slice { lower, upper, step });
    finish(state, kind, pos, end)
}

fn slice_step(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Result<(Option<NodeId>, usize), ParseError> {
    if !at(state, pos, TokenKind::Colon) {
        return Ok((None, pos));
    }
    optional_expression(source, state, pos + 1, budget)
}

pub(super) fn parse_double_starred_kvpairs(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_double_starred_kvpair(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_kvpair(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}
