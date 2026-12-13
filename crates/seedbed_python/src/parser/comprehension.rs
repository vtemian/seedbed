use super::{Parser, Step, not_yet};
use crate::tree::NodeId;

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_for_if_clauses(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_for_if_clause(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}
