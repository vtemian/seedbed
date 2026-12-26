use alloc::vec::Vec;

use super::{
    NameDefaultPair, Parser, SlashWithDefault, StarEtc, Step, end_offset, last_solid_end, matched,
    start_offset,
};
use crate::error::ParseError;
use crate::lexer::only_zeros;
use crate::text::TextRange;
use crate::tree::{
    Arg, Arguments, CmpOperator, CmpOperatorList, Expr, ExprContext, Literal, LiteralKind, Node,
    NodeId, NodeKind, NodeList, OptionalNodeList,
};

pub(super) fn node_range(state: &Parser, start: usize, end: usize) -> TextRange {
    TextRange {
        start: start_offset(state, start),
        end: end_offset(state, start, end),
    }
}

fn track_pattern(old: bool, kind: &NodeKind) -> bool {
    matches!(kind, NodeKind::Pattern(_)) || old
}

pub(super) fn add_node(
    state: &mut Parser,
    kind: NodeKind,
    start: usize,
    end: usize,
) -> Result<NodeId, ParseError> {
    let range = node_range(state, start, end);
    state.patterns = track_pattern(state.patterns, &kind);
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
        if only_zeros(source, range.start, range.end) {
            return LiteralKind::Int;
        }
        return LiteralKind::Float;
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

pub(super) fn finish_solid(
    state: &mut Parser,
    kind: NodeKind,
    start: usize,
    end: usize,
) -> Step<NodeId> {
    let range = TextRange {
        start: start_offset(state, start),
        end: last_solid_end(state, end, start),
    };
    state.patterns = track_pattern(state.patterns, &kind);
    let node = state.arena.push(Node { kind, range })?;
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

#[expect(
    clippy::vec_init_then_push,
    reason = "vec! has no model in the Aeneas library"
)]
pub(super) fn singleton_range(range: TextRange) -> Vec<TextRange> {
    let mut items = Vec::new();
    items.push(range);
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

pub(crate) fn widen(value: u32) -> usize {
    let b = value.to_le_bytes();
    usize::from(b[0])
        + 256 * usize::from(b[1])
        + 65_536 * usize::from(b[2])
        + 16_777_216 * usize::from(b[3])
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
    state.patterns = track_pattern(state.patterns, &kind);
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

pub(super) fn node_text_range(state: &Parser, id: NodeId) -> TextRange {
    let index = widen(id.0);
    if index >= state.arena.nodes.len() {
        return TextRange { start: 0, end: 0 };
    }
    state.arena.nodes[index].range
}

pub(super) struct ArgumentParts {
    pub(super) slash_without_default: Vec<NodeId>,
    pub(super) slash_with_default: Option<SlashWithDefault>,
    pub(super) plain_names: Vec<NodeId>,
    pub(super) names_with_default: Vec<NameDefaultPair>,
    pub(super) star_etc: Option<StarEtc>,
}

pub(super) fn name_default_pair(arg: NodeId, value: Option<NodeId>) -> NameDefaultPair {
    NameDefaultPair { arg, value }
}

pub(super) fn slash_with_default(
    plain_names: Vec<NodeId>,
    names_with_defaults: Vec<NameDefaultPair>,
) -> SlashWithDefault {
    SlashWithDefault {
        plain_names,
        names_with_defaults,
    }
}

pub(super) fn star_etc(
    vararg: Option<NodeId>,
    kwonlyargs: Vec<NameDefaultPair>,
    kwarg: Option<NodeId>,
) -> StarEtc {
    StarEtc {
        vararg,
        kwonlyargs,
        kwarg,
    }
}

pub(super) fn empty_parts() -> ArgumentParts {
    ArgumentParts {
        slash_without_default: Vec::new(),
        slash_with_default: None,
        plain_names: Vec::new(),
        names_with_default: Vec::new(),
        star_etc: None,
    }
}

pub(super) fn pair_names(pairs: &[NameDefaultPair]) -> Vec<NodeId> {
    let mut names = Vec::new();
    let mut index = 0;
    while index < pairs.len() {
        names.push(pairs[index].arg);
        index += 1;
    }
    names
}

pub(super) fn pair_defaults(pairs: &[NameDefaultPair]) -> Vec<NodeId> {
    let mut values = Vec::new();
    let mut index = 0;
    while index < pairs.len() {
        let value = pairs[index].value;
        if let Some(node) = value {
            values.push(node);
        }
        index += 1;
    }
    values
}

pub(super) fn pair_optional_defaults(pairs: &[NameDefaultPair]) -> Vec<Option<NodeId>> {
    let mut values = Vec::new();
    let mut index = 0;
    while index < pairs.len() {
        values.push(pairs[index].value);
        index += 1;
    }
    values
}

fn split_slash(
    without_default: Vec<NodeId>,
    with_default: Option<SlashWithDefault>,
) -> (Vec<NodeId>, Vec<NodeId>) {
    match with_default {
        Some(slash) => (
            seq_extend(
                seq_extend(without_default, &slash.plain_names),
                &pair_names(&slash.names_with_defaults),
            ),
            pair_defaults(&slash.names_with_defaults),
        ),
        None => (without_default, Vec::new()),
    }
}

pub(super) fn make_arguments(
    state: &mut Parser,
    parts: ArgumentParts,
    start: usize,
    end: usize,
) -> Result<NodeId, ParseError> {
    let ArgumentParts {
        slash_without_default,
        slash_with_default,
        plain_names,
        names_with_default,
        star_etc,
    } = parts;
    let (posonly, slash_defaults) = split_slash(slash_without_default, slash_with_default);
    let posonlyargs = add_list(state, &posonly)?;
    let positional = seq_extend(plain_names, &pair_names(&names_with_default));
    let args = add_list(state, &positional)?;
    let defaults = seq_extend(slash_defaults, &pair_defaults(&names_with_default));
    let defaults = add_list(state, &defaults)?;
    let (vararg, kwonly, kw_defaults, kwarg) = match &star_etc {
        Some(star) => (
            star.vararg,
            pair_names(&star.kwonlyargs),
            pair_optional_defaults(&star.kwonlyargs),
            star.kwarg,
        ),
        None => (None, Vec::new(), Vec::new(), None),
    };
    let kwonlyargs = add_list(state, &kwonly)?;
    let kw_defaults = add_optional_list(state, &kw_defaults)?;
    let kind = NodeKind::Arguments(Arguments {
        posonlyargs,
        args,
        vararg,
        kwonlyargs,
        kw_defaults,
        kwarg,
        defaults,
    });
    add_node(state, kind, start, end)
}

pub(super) fn empty_arguments(state: &mut Parser, pos: usize) -> Result<NodeId, ParseError> {
    make_arguments(state, empty_parts(), pos, pos)
}

pub(super) fn add_annotated_arg(
    state: &mut Parser,
    pos: usize,
    annotation: Option<NodeId>,
    end: usize,
) -> Step<NodeId> {
    let name = node_range(state, pos, pos + 1);
    let kind = NodeKind::Arg(Arg {
        arg: name,
        annotation,
        type_comment: None,
    });
    finish(state, kind, pos, end)
}

pub(super) fn add_arg(state: &mut Parser, pos: usize) -> Step<NodeId> {
    let name = node_range(state, pos, pos + 1);
    let kind = NodeKind::Arg(Arg {
        arg: name,
        annotation: None,
        type_comment: None,
    });
    finish(state, kind, pos, pos + 1)
}
