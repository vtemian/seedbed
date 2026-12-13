use super::{Parser, Step, not_yet};
use crate::tree::NodeId;

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_slice(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_double_starred_kvpairs(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_double_starred_kvpair(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_kvpair(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}
