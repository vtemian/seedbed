use super::expression::parse_expression;
use super::{Parser, Step, at, descend, no_match, not_yet};
use crate::token::TokenKind;
use crate::tree::NodeId;

pub(super) fn parse_params(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_parameters(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_slash_no_default(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_slash_with_default(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_star_etc(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_kwds(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_param_no_default(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_param_no_default_star_annotation(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_param_with_default(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_param_maybe_default(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_param(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_param_star_annotation(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_annotation(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_star_annotation(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_default(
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
