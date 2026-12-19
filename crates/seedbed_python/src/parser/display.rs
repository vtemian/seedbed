use alloc::vec::Vec;

use super::action::{finish, singleton_seq};
use super::expression::{parse_bitwise_or, parse_expression, parse_named_expression};
use super::{Parser, Step, at, descend, matched, no_match, optional};
use crate::error::ParseError;
use crate::token::TokenKind;
use crate::tree::{Expr, NodeId, NodeKind};

pub(super) struct PairSequence {
    pub(super) keys: Vec<Option<NodeId>>,
    pub(super) values: Vec<NodeId>,
    pub(super) end: usize,
}

pub(super) fn parse_slice(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    slice_raw(source, state, pos, budget)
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

fn plain_index(state: &Parser, pos: usize, end: usize, budget: usize) -> bool {
    budget > 32
        && !at(state, pos + 1, TokenKind::ColonEqual)
        && !at(state, end, TokenKind::ColonEqual)
}

fn slice_raw(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let (lower, after_lower) = optional_expression(source, state, pos, budget)?;
    if !at(state, after_lower, TokenKind::Colon) {
        if let Some(value) = lower
            && plain_index(state, pos, after_lower, budget)
        {
            return matched(value, after_lower);
        }
        return parse_named_expression(source, state, pos, budget);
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
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Vec<Option<NodeId>>, Vec<NodeId>)> {
    let budget = descend(state, pos, budget)?;
    let found = parse_double_starred_kvpair(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let start = PairSequence {
        keys: singleton_optional(first.value.0),
        values: singleton_seq(first.value.1),
        end: first.end,
    };
    let sequence = repeat_pairs(source, state, budget, start)?;
    let end = optional(state, sequence.end, TokenKind::Comma);
    matched((sequence.keys, sequence.values), end)
}

#[expect(
    clippy::vec_init_then_push,
    reason = "vec! has no model in the Aeneas library"
)]
pub(super) fn singleton_optional(key: Option<NodeId>) -> Vec<Option<NodeId>> {
    let mut keys = Vec::new();
    keys.push(key);
    keys
}

fn repeat_pairs(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: PairSequence,
) -> Result<PairSequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = comma_pair(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.keys.push(hit.value.0);
                sequence.values.push(hit.value.1);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

fn comma_pair(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Option<NodeId>, NodeId)> {
    if !at(state, pos, TokenKind::Comma) {
        return no_match();
    }
    parse_double_starred_kvpair(source, state, pos + 1, budget)
}

pub(super) fn parse_double_starred_kvpair(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Option<NodeId>, NodeId)> {
    let budget = descend(state, pos, budget)?;
    let found = unpacked_pair(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_kvpair(source, state, pos, budget)
}

fn unpacked_pair(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Option<NodeId>, NodeId)> {
    if !at(state, pos, TokenKind::DoubleStar) {
        return no_match();
    }
    let found = parse_bitwise_or(source, state, pos + 1, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    matched((None, value.value), value.end)
}

pub(super) fn parse_kvpair(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Option<NodeId>, NodeId)> {
    let budget = descend(state, pos, budget)?;
    let found = parse_expression(source, state, pos, budget)?;
    let Some(key) = found else {
        return no_match();
    };
    if !at(state, key.end, TokenKind::Colon) {
        return no_match();
    }
    let found = parse_expression(source, state, key.end + 1, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    matched((Some(key.value), value.value), value.end)
}
