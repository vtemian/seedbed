use alloc::vec::Vec;

use super::action::{finish, node_range};
use super::expression::{parse_expression, parse_star_expression};
use super::{
    Parser, Separated, Step, at, descend, first_item, matched, no_match, optional, repeat_separated,
};
use crate::token::TokenKind;
use crate::tree::{NodeId, NodeKind, TypeParam};

pub(super) fn parse_type_params(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lsqb) {
        return no_match();
    }
    let found = parse_type_param_seq(source, state, pos + 1, budget)?;
    let Some(params) = found else {
        return no_match();
    };
    if !at(state, params.end, TokenKind::Rsqb) {
        return no_match();
    }
    matched(params.value, params.end + 1)
}

pub(super) fn parse_type_param_seq(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let found = parse_type_param(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let start = first_item(first.value, first.end);
    let sequence = repeat_separated(source, state, budget, Separated::CommaTypeParam, start)?;
    let end = optional(state, sequence.end, TokenKind::Comma);
    matched(sequence.items, end)
}

pub(super) fn parse_type_param(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = type_var(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = type_var_tuple(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    param_spec(source, state, pos, budget)
}

fn type_var(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Name) {
        return no_match();
    }
    let found = parse_type_param_bound(source, state, pos + 1, budget)?;
    let (bound, after_bound) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, pos + 1),
    };
    let found = parse_type_param_default(source, state, after_bound, budget)?;
    let (default_value, end) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, after_bound),
    };
    let kind = NodeKind::TypeParam(TypeParam::TypeVar {
        name: node_range(state, pos, pos + 1),
        bound,
        default_value,
    });
    finish(state, kind, pos, end)
}

fn type_var_tuple(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Star) || !at(state, pos + 1, TokenKind::Name) {
        return no_match();
    }
    let found = parse_type_param_starred_default(source, state, pos + 2, budget)?;
    let (default_value, end) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, pos + 2),
    };
    let kind = NodeKind::TypeParam(TypeParam::TypeVarTuple {
        name: node_range(state, pos + 1, pos + 2),
        default_value,
    });
    finish(state, kind, pos, end)
}

fn param_spec(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::DoubleStar) || !at(state, pos + 1, TokenKind::Name) {
        return no_match();
    }
    let found = parse_type_param_default(source, state, pos + 2, budget)?;
    let (default_value, end) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, pos + 2),
    };
    let kind = NodeKind::TypeParam(TypeParam::ParamSpec {
        name: node_range(state, pos + 1, pos + 2),
        default_value,
    });
    finish(state, kind, pos, end)
}

pub(super) fn parse_type_param_bound(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Colon) {
        return no_match();
    }
    parse_expression(source, state, pos + 1, budget)
}

pub(super) fn parse_type_param_default(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Equal) {
        return no_match();
    }
    parse_expression(source, state, pos + 1, budget)
}

pub(super) fn parse_type_param_starred_default(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Equal) {
        return no_match();
    }
    parse_star_expression(source, state, pos + 1, budget)
}
