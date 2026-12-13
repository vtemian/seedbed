use super::{Parser, Step, not_yet};
use crate::tree::NodeId;

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_args(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_kwargs(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_starred_expression(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_kwarg_or_starred(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_kwarg_or_double_starred(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}
