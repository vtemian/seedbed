use super::{Parser, Step, not_yet};
use crate::tree::NodeId;

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_function_def(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_function_def_raw(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_func_type_comment(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_class_def(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

#[expect(dead_code, reason = "a stub until its rule is written")]
pub(super) fn parse_class_def_raw(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}
