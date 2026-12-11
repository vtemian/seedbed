use alloc::vec::Vec;

use super::{Parser, Step, end_offset, matched, start_offset};
use crate::error::ParseError;
use crate::text::TextRange;
use crate::tree::{ExprContext, Node, NodeId, NodeKind};

pub(super) fn add_node(
    state: Parser,
    kind: NodeKind,
    start: usize,
    end: usize,
) -> Result<(Parser, NodeId), ParseError> {
    let mut state = state;
    let range = TextRange {
        start: start_offset(&state, start),
        end: end_offset(&state, start, end),
    };
    let Ok(index) = u32::try_from(state.nodes.len()) else {
        return Err(ParseError::TooLarge);
    };
    state.nodes.push(Node { kind, range });
    Ok((state, NodeId(index)))
}

pub(super) fn finish(state: Parser, kind: NodeKind, start: usize, end: usize) -> Step<NodeId> {
    let (state, node) = add_node(state, kind, start, end)?;
    matched(state, node, end)
}

pub(super) fn store_name(state: Parser, pos: usize) -> Result<(Parser, NodeId), ParseError> {
    add_node(
        state,
        NodeKind::Name {
            ctx: ExprContext::Store,
        },
        pos,
        pos + 1,
    )
}

#[expect(
    clippy::vec_init_then_push,
    reason = "vec! has no model in the Aeneas library"
)]
pub(super) fn singleton_seq(node: NodeId) -> Vec<NodeId> {
    let mut items = Vec::new();
    items.push(node);
    items
}

pub(super) fn seq_extend(items: Vec<NodeId>, more: &[NodeId]) -> Vec<NodeId> {
    let mut items = items;
    let mut index = 0;
    while index < more.len() {
        items.push(more[index]);
        index += 1;
    }
    items
}
