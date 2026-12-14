use alloc::vec::Vec;

use super::{Parser, Step, end_offset, matched, start_offset};
use crate::error::ParseError;
use crate::text::TextRange;
use crate::tree::{
    CmpOperator, CmpOperatorList, Expr, ExprContext, Literal, LiteralKind, Node, NodeId, NodeKind,
    NodeList, OptionalNodeList,
};

pub(super) fn node_range(state: &Parser, start: usize, end: usize) -> TextRange {
    TextRange {
        start: start_offset(state, start),
        end: end_offset(state, start, end),
    }
}

pub(super) fn add_node(
    state: &mut Parser,
    kind: NodeKind,
    start: usize,
    end: usize,
) -> Result<NodeId, ParseError> {
    let range = node_range(state, start, end);
    state.arena.push(Node { kind, range })
}

pub(super) fn add_name(
    state: &mut Parser,
    ctx: ExprContext,
    pos: usize,
) -> Result<NodeId, ParseError> {
    let range = node_range(state, pos, pos + 1);
    let kind = NodeKind::Expr(Expr::Name { id: range, ctx });
    state.arena.push(Node { kind, range })
}

pub(super) fn add_constant(state: &mut Parser, literal: LiteralKind, pos: usize) -> Step<NodeId> {
    let range = node_range(state, pos, pos + 1);
    push_constant(
        state,
        Literal {
            range,
            kind: literal,
        },
        pos,
    )
}

pub(super) fn add_number(source: &[u8], state: &mut Parser, pos: usize) -> Step<NodeId> {
    let range = node_range(state, pos, pos + 1);
    let kind = number_kind(source, range);
    push_constant(state, Literal { range, kind }, pos)
}

fn push_constant(state: &mut Parser, value: Literal, pos: usize) -> Step<NodeId> {
    let range = value.range;
    let kind = NodeKind::Expr(Expr::Constant { value, kind: None });
    let node = state.arena.push(Node { kind, range })?;
    matched(node, pos + 1)
}

pub(super) fn add_list(state: &mut Parser, items: &[NodeId]) -> Result<NodeList, ParseError> {
    state.arena.push_list(items)
}

pub(super) fn add_optional_list(
    state: &mut Parser,
    items: &[Option<NodeId>],
) -> Result<OptionalNodeList, ParseError> {
    state.arena.push_optional_list(items)
}

pub(super) fn add_cmp_operators(
    state: &mut Parser,
    items: &[CmpOperator],
) -> Result<CmpOperatorList, ParseError> {
    state.arena.push_cmp_operators(items)
}

fn number_kind(source: &[u8], range: TextRange) -> LiteralKind {
    if range.end <= range.start || range.end > source.len() {
        return LiteralKind::Int;
    }
    let last = source[range.end - 1];
    if last == b'j' || last == b'J' {
        return LiteralKind::Complex;
    }
    if range.end - range.start >= 2 && source[range.start] == b'0' {
        let base = source[range.start + 1];
        if base == b'x'
            || base == b'X'
            || base == b'o'
            || base == b'O'
            || base == b'b'
            || base == b'B'
        {
            return LiteralKind::Int;
        }
    }
    if has_float_mark(source, range.start, range.end) {
        return LiteralKind::Float;
    }
    LiteralKind::Int
}

fn has_float_mark(source: &[u8], start: usize, end: usize) -> bool {
    let mut index = start;
    while index < end && index < source.len() {
        let byte = source[index];
        if byte == b'.' || byte == b'e' || byte == b'E' {
            return true;
        }
        index += 1;
    }
    false
}

pub(super) fn finish(state: &mut Parser, kind: NodeKind, start: usize, end: usize) -> Step<NodeId> {
    let node = add_node(state, kind, start, end)?;
    matched(node, end)
}

pub(super) fn store_name(state: &mut Parser, pos: usize) -> Result<NodeId, ParseError> {
    add_name(state, ExprContext::Store, pos)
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

pub(super) fn seq_insert_in_front(first: NodeId, rest: &[NodeId]) -> Vec<NodeId> {
    seq_extend(singleton_seq(first), rest)
}

pub(super) enum Shape {
    Constant(Literal, Option<Literal>),
    Joined(NodeList),
    Other,
}

pub(super) fn widen(value: u32) -> usize {
    let mut rest = value;
    let mut step: u32 = 2_147_483_648;
    let mut weight: usize = 2_147_483_648;
    let mut total: usize = 0;
    while step > 0 {
        if rest >= step {
            rest -= step;
            total += weight;
        }
        step /= 2;
        weight /= 2;
    }
    total
}

pub(super) fn shape_of(state: &Parser, id: NodeId) -> Shape {
    let index = widen(id.0);
    if index >= state.arena.nodes.len() {
        return Shape::Other;
    }
    let range = state.arena.nodes[index].range;
    let kind = &state.arena.nodes[index].kind;
    if let NodeKind::Expr(Expr::Constant { value, kind }) = kind {
        let literal = Literal {
            range,
            kind: value.kind,
        };
        return Shape::Constant(literal, *kind);
    }
    if let NodeKind::Expr(Expr::JoinedStr { values }) = kind {
        return Shape::Joined(*values);
    }
    Shape::Other
}

pub(super) fn template_list(state: &Parser, id: NodeId) -> Option<NodeList> {
    let index = widen(id.0);
    if index >= state.arena.nodes.len() {
        return None;
    }
    if let NodeKind::Expr(Expr::TemplateStr { values }) = &state.arena.nodes[index].kind {
        return Some(*values);
    }
    None
}

pub(super) fn list_items(state: &Parser, list: NodeList) -> Vec<NodeId> {
    let start = widen(list.start);
    let count = widen(list.len);
    let mut items = Vec::new();
    let mut offset = 0;
    while offset < count && start + offset < state.arena.lists.len() {
        items.push(state.arena.lists[start + offset]);
        offset += 1;
    }
    items
}

pub(super) fn add_with_range(
    state: &mut Parser,
    kind: NodeKind,
    range: TextRange,
) -> Result<NodeId, ParseError> {
    state.arena.push(Node { kind, range })
}

pub(super) fn add_literal(
    state: &mut Parser,
    literal: Literal,
    unicode: Option<Literal>,
) -> Result<NodeId, ParseError> {
    let kind = NodeKind::Expr(Expr::Constant {
        value: literal,
        kind: unicode,
    });
    add_with_range(state, kind, literal.range)
}

pub(super) fn node_start(state: &Parser, id: NodeId) -> usize {
    let index = widen(id.0);
    if index >= state.arena.nodes.len() {
        return 0;
    }
    state.arena.nodes[index].range.start
}
