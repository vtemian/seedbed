use alloc::vec::Vec;

use super::action::{
    Shape, add_constant, add_list, add_literal, add_name, add_node, add_with_range, finish,
    list_items, node_range, node_start, seq_extend, seq_insert_in_front, shape_of, singleton_seq,
    template_list, widen,
};
use super::statement::parse_annotated_rhs;
use super::{
    Memoized, Parser, Sequence, Step, at, descend, matched, memoized, no_match, optional, token_at,
};
use crate::error::ParseError;
use crate::lexer::conversion_letter;
use crate::text::TextRange;
use crate::token::{Token, TokenKind};
use crate::tree::{Expr, ExprContext, Literal, LiteralKind, NodeId, NodeKind};

#[derive(Clone, Copy)]
struct Item {
    node: NodeId,
    literal: Option<Literal>,
    unicode: Option<Literal>,
    empty: bool,
}

struct Field {
    value: NodeId,
    debug: bool,
    conversion: Option<NodeId>,
    format: Option<NodeId>,
}

#[expect(
    clippy::manual_is_ascii_check,
    reason = "Aeneas has no model for is_ascii_alphabetic"
)]
fn is_letter(byte: u8) -> bool {
    matches!(byte, b'a'..=b'z' | b'A'..=b'Z')
}

fn prefix_end(source: &[u8], range: TextRange) -> usize {
    let mut index = range.start;
    while index < range.end && index < source.len() && is_letter(source[index]) {
        index += 1;
    }
    index
}

fn prefix_has(source: &[u8], range: TextRange, lower: u8, upper: u8) -> bool {
    let end = prefix_end(source, range);
    let mut index = range.start;
    while index < end {
        if source[index] == lower || source[index] == upper {
            return true;
        }
        index += 1;
    }
    false
}

fn string_kind(source: &[u8], range: TextRange) -> LiteralKind {
    if prefix_has(source, range, b'b', b'B') {
        LiteralKind::Bytes
    } else {
        LiteralKind::Str
    }
}

fn content_range(source: &[u8], range: TextRange) -> TextRange {
    let open = prefix_end(source, range);
    let nothing = TextRange {
        start: range.end,
        end: range.end,
    };
    if range.end > source.len() || open >= range.end {
        return nothing;
    }
    let quote = source[open];
    let room = range.end - open;
    let triple = room >= 6 && source[open + 1] == quote && source[open + 2] == quote;
    let width = if triple { 3 } else { 1 };
    if room < 2 * width {
        return nothing;
    }
    TextRange {
        start: open + width,
        end: range.end - width,
    }
}

fn continuation_width(source: &[u8], index: usize, end: usize) -> usize {
    if source[index] != b'\\' || index + 1 >= end {
        return 0;
    }
    let next = source[index + 1];
    if next == b'\n' {
        return 2;
    }
    if next != b'\r' {
        return 0;
    }
    if index + 2 < end && source[index + 2] == b'\n' {
        3
    } else {
        2
    }
}

fn text_is_empty(source: &[u8], range: TextRange, raw: bool) -> bool {
    if range.end > source.len() {
        return false;
    }
    if raw {
        return range.start >= range.end;
    }
    let mut index = range.start;
    while index < range.end {
        let width = continuation_width(source, index, range.end);
        if width == 0 {
            return false;
        }
        index += width;
    }
    true
}

fn plain_is_empty(source: &[u8], range: TextRange) -> bool {
    let raw = prefix_has(source, range, b'r', b'R');
    text_is_empty(source, content_range(source, range), raw)
}

fn is_string_start(kind: TokenKind) -> bool {
    kind == TokenKind::FstringStart || kind == TokenKind::TstringStart
}

fn is_string_end(kind: TokenKind) -> bool {
    kind == TokenKind::FstringEnd || kind == TokenKind::TstringEnd
}

fn has_wide_format(tokens: &[Token], pos: usize) -> bool {
    if pos < 64 || pos >= tokens.len() {
        return false;
    }
    let stop = pos - 63;
    let mut i = pos;
    while i > stop {
        i -= 1;
        let kind = tokens[i].kind;
        if is_string_start(kind) {
            return false;
        }
        if is_string_end(kind) {
            return true;
        }
    }
    true
}

fn string_openers(tokens: &[Token]) -> Vec<usize> {
    let mut openers = Vec::with_capacity(tokens.len());
    let mut i = 0;
    let mut top = 0;
    while i < tokens.len() {
        openers.push(top);
        let kind = tokens[i].kind;
        if is_string_start(kind) {
            top = i + 1;
        } else if is_string_end(kind) && top > 0 {
            top = openers[top - 1];
        }
        i += 1;
    }
    openers
}

fn prepare_format(state: &mut Parser, pos: usize) {
    if state.openers.is_empty() && has_wide_format(&state.tokens, pos) {
        state.openers = string_openers(&state.tokens);
    }
}

fn format_raw(source: &[u8], state: &Parser, pos: usize) -> bool {
    if pos < state.openers.len() {
        let top = state.openers[pos];
        if top > 0 && top <= state.tokens.len() {
            return prefix_has(source, token_at(state, top - 1).range, b'r', b'R');
        }
        return false;
    }
    enclosing_raw(source, state, pos)
}

fn enclosing_raw(source: &[u8], state: &Parser, pos: usize) -> bool {
    let mut index = pos;
    let mut depth: usize = 0;
    while index > 0 && index <= state.tokens.len() {
        index -= 1;
        let token = token_at(state, index);
        if is_string_end(token.kind) {
            depth += 1;
        } else if is_string_start(token.kind) {
            if depth == 0 {
                return prefix_has(source, token.range, b'r', b'R');
            }
            depth -= 1;
        }
    }
    false
}

fn room_for(
    state: &mut Parser,
    filler: NodeId,
    length: usize,
    extra: usize,
) -> Result<(), ParseError> {
    let capacity = widen(u32::MAX);
    if extra <= capacity && length <= capacity - extra {
        return Ok(());
    }
    fill_lists(state, filler, length)?;
    fill_lists(state, filler, extra)?;
    Err(ParseError::TooLarge)
}

fn fill_lists(state: &mut Parser, filler: NodeId, count: usize) -> Result<(), ParseError> {
    let mut index = 0;
    while index < count {
        match u32::try_from(state.arena.lists.len()) {
            Ok(_) => state.arena.lists.push(filler),
            Err(_) => return Err(ParseError::TooLarge),
        }
        index += 1;
    }
    Ok(())
}

fn node_item(state: &Parser, node: NodeId) -> Item {
    match shape_of(state, node) {
        Shape::Constant(literal, unicode) => Item {
            node,
            literal: Some(literal),
            unicode,
            empty: false,
        },
        Shape::Joined(_) | Shape::Other => Item {
            node,
            literal: None,
            unicode: None,
            empty: false,
        },
    }
}

fn nodes_items(state: &Parser, items: Vec<Item>, nodes: &[NodeId]) -> Vec<Item> {
    let mut items = items;
    let mut index = 0;
    while index < nodes.len() {
        items.push(node_item(state, nodes[index]));
        index += 1;
    }
    items
}

fn part_items(
    source: &[u8],
    state: &mut Parser,
    items: Vec<Item>,
    part: NodeId,
) -> Result<Vec<Item>, ParseError> {
    match shape_of(state, part) {
        Shape::Constant(literal, unicode) => {
            room_for(state, part, items.len(), 1)?;
            let mut items = items;
            let empty = plain_is_empty(source, literal.range);
            items.push(Item {
                node: part,
                literal: Some(literal),
                unicode,
                empty,
            });
            Ok(items)
        }
        Shape::Joined(list) => {
            let nodes = list_items(state, list);
            room_for(state, part, items.len(), nodes.len())?;
            Ok(nodes_items(state, items, &nodes))
        }
        Shape::Other => {
            room_for(state, part, items.len(), 1)?;
            let mut items = items;
            items.push(node_item(state, part));
            Ok(items)
        }
    }
}

fn flatten_parts(
    source: &[u8],
    state: &mut Parser,
    parts: &[NodeId],
) -> Result<Vec<Item>, ParseError> {
    let mut items = Vec::new();
    let mut index = 0;
    while index < parts.len() {
        items = part_items(source, state, items, parts[index])?;
        index += 1;
    }
    Ok(items)
}

fn run_end_loop(items: &[Item], from: usize) -> usize {
    let mut end = from;
    while end < items.len() && items[end].literal.is_some() {
        end += 1;
    }
    end
}

fn run_end(items: &[Item], from: usize) -> usize {
    let end = from + 1;
    match items[from].literal {
        None => end,
        Some(_) => run_end_loop(items, end),
    }
}

fn all_empty(items: &[Item], from: usize, to: usize) -> bool {
    let mut index = from;
    while index < to {
        if !items[index].empty {
            return false;
        }
        index += 1;
    }
    true
}

fn fold_run(
    state: &mut Parser,
    items: &[Item],
    from: usize,
    to: usize,
    values: Vec<NodeId>,
) -> Result<Vec<NodeId>, ParseError> {
    let mut values = values;
    let first = items[from];
    let Some(first_literal) = first.literal else {
        values.push(first.node);
        return Ok(values);
    };
    if all_empty(items, from, to) {
        return Ok(values);
    }
    if to == from + 1 {
        values.push(first.node);
        return Ok(values);
    }
    let last = items[to - 1];
    let end = match last.literal {
        Some(literal) => literal.range.end,
        None => first_literal.range.end,
    };
    let range = TextRange {
        start: first_literal.range.start,
        end,
    };
    let literal = Literal {
        range,
        kind: first_literal.kind,
    };
    let merged = add_literal(state, literal, first.unicode)?;
    values.push(merged);
    Ok(values)
}

fn fold_items(state: &mut Parser, items: &[Item]) -> Result<Vec<NodeId>, ParseError> {
    let mut values = Vec::new();
    let mut index = 0;
    while index < items.len() {
        let end = run_end(items, index);
        values = fold_run(state, items, index, end, values)?;
        index = end;
    }
    Ok(values)
}

fn any_joined(state: &Parser, parts: &[NodeId]) -> bool {
    let mut index = 0;
    while index < parts.len() {
        match shape_of(state, parts[index]) {
            Shape::Joined(_) => return true,
            Shape::Constant(..) | Shape::Other => {}
        }
        index += 1;
    }
    false
}

fn first_constant(state: &Parser, parts: &[NodeId]) -> (LiteralKind, Option<Literal>) {
    if parts.is_empty() {
        return (LiteralKind::Str, None);
    }
    match shape_of(state, parts[0]) {
        Shape::Constant(literal, unicode) => (literal.kind, unicode),
        Shape::Joined(_) | Shape::Other => (LiteralKind::Str, None),
    }
}

fn concatenate_constants(
    state: &mut Parser,
    parts: &[NodeId],
    pos: usize,
    end: usize,
) -> Step<NodeId> {
    if parts.len() == 1 {
        return matched(parts[0], end);
    }
    let (kind, unicode) = first_constant(state, parts);
    let range = node_range(state, pos, end);
    let node = add_literal(state, Literal { range, kind }, unicode)?;
    matched(node, end)
}

fn concatenate_strings(
    source: &[u8],
    state: &mut Parser,
    parts: &[NodeId],
    pos: usize,
    end: usize,
) -> Step<NodeId> {
    if !any_joined(state, parts) {
        return concatenate_constants(state, parts, pos, end);
    }
    let items = flatten_parts(source, state, parts)?;
    let values = fold_items(state, &items)?;
    let list = add_list(state, &values)?;
    finish(
        state,
        NodeKind::Expr(Expr::JoinedStr { values: list }),
        pos,
        end,
    )
}

pub(super) fn parse_string(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::String) {
        return no_match();
    }
    let range = token_at(state, pos).range;
    let kind = string_kind(source, range);
    let literal = Literal { range, kind };
    let node = add_literal(state, literal, unicode_marker(source, range))?;
    matched(node, pos + 1)
}

fn unicode_marker(source: &[u8], range: TextRange) -> Option<Literal> {
    if range.start < source.len() && source[range.start] == b'u' {
        Some(Literal {
            range: TextRange {
                start: range.start,
                end: range.start + 1,
            },
            kind: LiteralKind::Str,
        })
    } else {
        None
    }
}

pub(super) fn parse_strings(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if budget > 32 && single_string(state, pos) {
        return parse_string(source, state, pos, budget);
    }
    memoized(source, state, pos, budget, Memoized::Strings)
}

pub(super) fn strings_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if single_string(state, pos) {
        return parse_string(source, state, pos, budget);
    }
    strings_full(source, state, pos, budget)
}

#[inline]
fn single_string(state: &Parser, pos: usize) -> bool {
    at(state, pos, TokenKind::String)
        && !at(state, pos + 1, TokenKind::String)
        && !at(state, pos + 1, TokenKind::FstringStart)
}

fn strings_full(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let empty = Sequence {
        items: Vec::new(),
        end: pos,
    };
    let sequence = repeat_string_part(source, state, budget, empty)?;
    if sequence.end > pos {
        return concatenate_strings(source, state, &sequence.items, pos, sequence.end);
    }
    template_strings(source, state, pos, budget)
}

fn repeat_string_part(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = string_part(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

fn string_part(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_fstring(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_string(source, state, pos, budget)
}

fn template_strings(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let empty = Sequence {
        items: Vec::new(),
        end: pos,
    };
    let sequence = repeat_tstring(source, state, budget, empty)?;
    if sequence.end == pos {
        return no_match();
    }
    concatenate_tstrings(state, &sequence.items, pos, sequence.end)
}

fn repeat_tstring(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = parse_tstring(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

fn template_part_items(
    state: &mut Parser,
    items: Vec<Item>,
    part: NodeId,
) -> Result<Vec<Item>, ParseError> {
    let nodes = match template_list(state, part) {
        Some(list) => list_items(state, list),
        None => singleton_seq(part),
    };
    room_for(state, part, items.len(), nodes.len())?;
    Ok(nodes_items(state, items, &nodes))
}

fn template_items(state: &mut Parser, parts: &[NodeId]) -> Result<Vec<Item>, ParseError> {
    let mut items = Vec::new();
    let mut index = 0;
    while index < parts.len() {
        items = template_part_items(state, items, parts[index])?;
        index += 1;
    }
    Ok(items)
}

fn concatenate_tstrings(
    state: &mut Parser,
    parts: &[NodeId],
    pos: usize,
    end: usize,
) -> Step<NodeId> {
    let items = template_items(state, parts)?;
    let values = fold_items(state, &items)?;
    let list = add_list(state, &values)?;
    finish(
        state,
        NodeKind::Expr(Expr::TemplateStr { values: list }),
        pos,
        end,
    )
}

fn escape_end(source: &[u8], index: usize, end: usize, raw: bool, named: bool) -> (usize, bool) {
    let next = index + 1;
    if next >= end {
        return (end, named);
    }
    let escaped = source[next];
    if escaped == b'{' || escaped == b'}' {
        return (next, named);
    }
    if !raw && escaped == b'N' && next + 1 < end && source[next + 1] == b'{' {
        return (next + 2, true);
    }
    (next + 1, named)
}

fn is_brace(byte: u8) -> bool {
    matches!(byte, b'{' | b'}')
}

#[derive(Clone, Copy)]
struct PairScan {
    index: usize,
    named: bool,
    last: usize,
}

fn pair_step(source: &[u8], end: usize, raw: bool, scan: PairScan) -> PairScan {
    let byte = source[scan.index];
    let closes_name = byte == b'}' && scan.named;
    if closes_name {
        return PairScan {
            index: scan.index + 1,
            named: false,
            last: scan.index + 1,
        };
    }
    if is_brace(byte) {
        let next = if end - scan.index >= 2 {
            scan.index + 2
        } else {
            end
        };
        return PairScan {
            index: next,
            named: scan.named,
            last: next,
        };
    }
    if byte == b'\\' {
        let (next, named) = escape_end(source, scan.index, end, raw, scan.named);
        return PairScan {
            index: next,
            named,
            last: scan.last,
        };
    }
    PairScan {
        index: scan.index + 1,
        named: scan.named,
        last: scan.last,
    }
}

fn last_pair_end(source: &[u8], range: TextRange, raw: bool) -> usize {
    let mut scan = PairScan {
        index: range.start,
        named: false,
        last: range.start,
    };
    while scan.index < range.end && range.end <= source.len() {
        scan = pair_step(source, range.end, raw, scan);
    }
    scan.last
}

fn trimmed_range(source: &[u8], range: TextRange, raw: bool) -> TextRange {
    let last = last_pair_end(source, range, raw);
    let tail = TextRange {
        start: last,
        end: range.end,
    };
    if last > range.start && last < range.end && text_is_empty(source, tail, raw) {
        TextRange {
            start: range.start,
            end: last,
        }
    } else {
        range
    }
}

fn piece_count(source: &[u8], range: TextRange, raw: bool) -> usize {
    let mut scan = PairScan {
        index: range.start,
        named: false,
        last: range.start,
    };
    let mut start = range.start;
    let mut count = 0;
    while scan.index < range.end && range.end <= source.len() {
        scan = pair_step(source, range.end, raw, scan);
        if scan.last > start {
            let piece = TextRange {
                start,
                end: scan.last,
            };
            if !text_is_empty(source, piece, raw) {
                count = pieces_added(count, 1);
            }
            start = scan.last;
        }
    }
    let tail = TextRange {
        start,
        end: range.end,
    };
    if start < range.end && !text_is_empty(source, tail, raw) {
        count = pieces_added(count, 1);
    }
    count
}

fn pieces_added(total: usize, extra: usize) -> usize {
    if total >= 2 || extra >= 2 {
        return 2;
    }
    let sum = total + extra;
    if sum >= 2 { 2 } else { sum }
}

fn text_pieces(source: &[u8], state: &Parser, nodes: &[NodeId], raw: bool) -> usize {
    let mut total = 0;
    let mut index = 0;
    while index < nodes.len() {
        match shape_of(state, nodes[index]) {
            Shape::Constant(literal, _) => {
                total = pieces_added(total, piece_count(source, literal.range, raw));
            }
            Shape::Joined(_) | Shape::Other => return 0,
        }
        index += 1;
    }
    total
}

fn trimmed_literal(source: &[u8], literal: Literal, raw: bool) -> Option<Literal> {
    let range = trimmed_range(source, literal.range, raw);
    if range.end == literal.range.end {
        None
    } else {
        Some(Literal {
            range,
            kind: literal.kind,
        })
    }
}

fn joined_values(
    source: &[u8],
    state: &mut Parser,
    nodes: &[NodeId],
    raw: bool,
) -> Result<Vec<NodeId>, ParseError> {
    let mut values = Vec::new();
    let mut index = 0;
    while index < nodes.len() {
        values = node_values(source, state, values, nodes[index], raw)?;
        index += 1;
    }
    Ok(values)
}

fn node_values(
    source: &[u8],
    state: &mut Parser,
    values: Vec<NodeId>,
    node: NodeId,
    raw: bool,
) -> Result<Vec<NodeId>, ParseError> {
    let mut values = values;
    match shape_of(state, node) {
        Shape::Constant(literal, _) => {
            if text_is_empty(source, literal.range, raw) {
                return Ok(values);
            }
            room_for(state, node, values.len(), 1)?;
            match trimmed_literal(source, literal, raw) {
                Some(trimmed) => values.push(add_literal(state, trimmed, None)?),
                None => values.push(node),
            }
            Ok(values)
        }
        Shape::Joined(list) => {
            let more = list_items(state, list);
            room_for(state, node, values.len(), more.len())?;
            Ok(seq_extend(values, &more))
        }
        Shape::Other => {
            room_for(state, node, values.len(), 1)?;
            values.push(node);
            Ok(values)
        }
    }
}

pub(super) fn parse_fstring(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::FstringStart) {
        return no_match();
    }
    let empty = Sequence {
        items: Vec::new(),
        end: pos + 1,
    };
    let sequence = repeat_fstring_middle(source, state, budget, empty)?;
    if !at(state, sequence.end, TokenKind::FstringEnd) {
        return no_match();
    }
    let raw = prefix_has(source, token_at(state, pos).range, b'r', b'R');
    let values = joined_values(source, state, &sequence.items, raw)?;
    let list = add_list(state, &values)?;
    let kind = NodeKind::Expr(Expr::JoinedStr { values: list });
    finish(state, kind, pos, sequence.end + 1)
}

fn repeat_fstring_middle(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = parse_fstring_middle(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

pub(super) fn parse_fstring_middle(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_fstring_replacement_field(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    if !at(state, pos, TokenKind::FstringMiddle) {
        return no_match();
    }
    add_constant(state, LiteralKind::Str, pos)
}

pub(super) fn parse_fstring_replacement_field(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lbrace) {
        return no_match();
    }
    let found = parse_annotated_rhs(source, state, pos + 1, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    let debug = at(state, value.end, TokenKind::Equal);
    let after_equal = optional(state, value.end, TokenKind::Equal);
    let found = parse_fstring_conversion(source, state, after_equal, budget)?;
    let (conversion, after_bang) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, after_equal),
    };
    let found = parse_fstring_full_format_spec(source, state, after_bang, budget)?;
    let (format, close) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, after_bang),
    };
    if !at(state, close, TokenKind::Rbrace) {
        return no_match();
    }
    let field = Field {
        value: value.value,
        debug,
        conversion,
        format,
    };
    build_field(source, state, pos, close, &field)
}

fn conversion_at(source: &[u8], start: usize) -> u32 {
    if start < source.len() {
        u32::from(conversion_letter(source, start).0)
    } else {
        u32::MAX
    }
}

fn after(source: &[u8], index: usize) -> usize {
    if index < source.len() {
        index + 1
    } else {
        index
    }
}

fn conversion_code(source: &[u8], state: &Parser, field: &Field) -> u32 {
    match field.conversion {
        Some(name) => conversion_at(source, node_start(state, name)),
        None => match field.format {
            Some(_) => u32::MAX,
            None => {
                if field.debug {
                    114
                } else {
                    u32::MAX
                }
            }
        },
    }
}

fn debug_end(source: &[u8], state: &Parser, close: usize, field: &Field) -> usize {
    match field.conversion {
        Some(name) => node_start(state, name),
        None => match field.format {
            Some(format) => after(source, node_start(state, format)),
            None => token_at(state, close).range.end,
        },
    }
}

fn build_field(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    close: usize,
    field: &Field,
) -> Step<NodeId> {
    let conversion = conversion_code(source, state, field);
    let end = close + 1;
    let kind = NodeKind::Expr(Expr::FormattedValue {
        value: field.value,
        conversion,
        format_spec: field.format,
    });
    let formatted = add_node(state, kind, pos, end)?;
    if !field.debug {
        return matched(formatted, end);
    }
    let stop = debug_end(source, state, close, field);
    let start = token_at(state, pos).range.start;
    let text_end = if stop > 0 { stop - 1 } else { stop };
    let text = TextRange {
        start: after(source, start),
        end: text_end,
    };
    let literal = Literal {
        range: text,
        kind: LiteralKind::Str,
    };
    let constant = add_literal(state, literal, None)?;
    let rest = singleton_seq(formatted);
    let values = seq_insert_in_front(constant, &rest);
    let list = add_list(state, &values)?;
    let kind = NodeKind::Expr(Expr::JoinedStr { values: list });
    let range = TextRange { start, end: stop };
    let joined = add_with_range(state, kind, range)?;
    matched(joined, end)
}

pub(super) fn parse_fstring_conversion(
    _source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Exclamation) || !at(state, pos + 1, TokenKind::Name) {
        return no_match();
    }
    let name = add_name(state, ExprContext::Load, pos + 1)?;
    matched(name, pos + 2)
}

pub(super) fn parse_fstring_full_format_spec(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Colon) {
        return no_match();
    }
    let empty = Sequence {
        items: Vec::new(),
        end: pos + 1,
    };
    let sequence = repeat_format_spec(source, state, budget, empty)?;
    prepare_format(state, pos);
    let raw = format_raw(source, state, pos);
    if text_pieces(source, state, &sequence.items, raw) >= 2 {
        let range = node_range(state, pos, sequence.end);
        let literal = Literal {
            range,
            kind: LiteralKind::Str,
        };
        let node = add_literal(state, literal, None)?;
        return matched(node, sequence.end);
    }
    let nodes = joined_values(source, state, &sequence.items, raw)?;
    let items = nodes_items(state, Vec::new(), &nodes);
    let values = fold_items(state, &items)?;
    let list = add_list(state, &values)?;
    let kind = NodeKind::Expr(Expr::JoinedStr { values: list });
    finish(state, kind, pos, sequence.end)
}

fn repeat_format_spec(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = parse_fstring_format_spec(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

pub(super) fn parse_fstring_format_spec(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if at(state, pos, TokenKind::FstringMiddle) {
        return add_constant(state, LiteralKind::Str, pos);
    }
    parse_fstring_replacement_field(source, state, pos, budget)
}

pub(super) fn parse_tstring(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    tstring_raw(source, state, pos, budget)
}

pub(super) fn tstring_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if !at(state, pos, TokenKind::TstringStart) {
        return no_match();
    }
    let empty = Sequence {
        items: Vec::new(),
        end: pos + 1,
    };
    let sequence = repeat_tstring_middle(source, state, budget, empty)?;
    if !at(state, sequence.end, TokenKind::TstringEnd) {
        return no_match();
    }
    let raw = prefix_has(source, token_at(state, pos).range, b'r', b'R');
    let values = joined_values(source, state, &sequence.items, raw)?;
    let list = add_list(state, &values)?;
    let kind = NodeKind::Expr(Expr::TemplateStr { values: list });
    finish(state, kind, pos, sequence.end + 1)
}

fn repeat_tstring_middle(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = parse_tstring_middle(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

pub(super) fn parse_tstring_middle(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_tstring_replacement_field(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    if !at(state, pos, TokenKind::TstringMiddle) {
        return no_match();
    }
    add_constant(state, LiteralKind::Str, pos)
}

struct Template {
    field: Field,
    text: TextRange,
    open: usize,
    close: usize,
}

fn interpolation_text(state: &Parser, open: usize, delimiter: usize) -> TextRange {
    TextRange {
        start: token_at(state, open).range.end,
        end: token_at(state, delimiter).range.start,
    }
}

pub(super) fn parse_tstring_replacement_field(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lbrace) {
        return no_match();
    }
    let found = parse_annotated_rhs(source, state, pos + 1, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    let debug = at(state, value.end, TokenKind::Equal);
    let after_equal = optional(state, value.end, TokenKind::Equal);
    let found = parse_fstring_conversion(source, state, after_equal, budget)?;
    let (conversion, after_bang) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, after_equal),
    };
    let found = parse_tstring_full_format_spec(source, state, after_bang, budget)?;
    let (format, close) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, after_bang),
    };
    if !at(state, close, TokenKind::Rbrace) {
        return no_match();
    }
    let template = Template {
        field: Field {
            value: value.value,
            debug,
            conversion,
            format,
        },
        text: interpolation_text(state, pos, value.end),
        open: pos,
        close,
    };
    build_interpolation(source, state, &template)
}

fn build_interpolation(source: &[u8], state: &mut Parser, template: &Template) -> Step<NodeId> {
    let field = &template.field;
    let pos = template.open;
    let close = template.close;
    let conversion = conversion_code(source, state, field);
    let end = close + 1;
    let kind = NodeKind::Expr(Expr::Interpolation {
        value: field.value,
        str: Literal {
            range: template.text,
            kind: LiteralKind::Str,
        },
        conversion,
        format_spec: field.format,
    });
    let interpolation = add_node(state, kind, pos, end)?;
    if !field.debug {
        return matched(interpolation, end);
    }
    debug_pair(source, state, template, interpolation)
}

fn debug_pair(
    source: &[u8],
    state: &mut Parser,
    template: &Template,
    interpolation: NodeId,
) -> Step<NodeId> {
    let pos = template.open;
    let close = template.close;
    let stop = debug_end(source, state, close, &template.field);
    let start = token_at(state, pos).range.start;
    let text_end = if stop > 0 { stop - 1 } else { stop };
    let literal = Literal {
        range: TextRange {
            start: after(source, start),
            end: text_end,
        },
        kind: LiteralKind::Str,
    };
    let constant = add_literal(state, literal, None)?;
    let rest = singleton_seq(interpolation);
    let values = seq_insert_in_front(constant, &rest);
    let list = add_list(state, &values)?;
    let kind = NodeKind::Expr(Expr::JoinedStr { values: list });
    let range = TextRange { start, end: stop };
    let joined = add_with_range(state, kind, range)?;
    matched(joined, close + 1)
}

pub(super) fn parse_tstring_full_format_spec(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Colon) {
        return no_match();
    }
    let empty = Sequence {
        items: Vec::new(),
        end: pos + 1,
    };
    let sequence = repeat_tstring_format_spec(source, state, budget, empty)?;
    prepare_format(state, pos);
    let raw = format_raw(source, state, pos);
    if text_pieces(source, state, &sequence.items, raw) >= 2 {
        let range = node_range(state, pos, sequence.end);
        let literal = Literal {
            range,
            kind: LiteralKind::Str,
        };
        let node = add_literal(state, literal, None)?;
        return matched(node, sequence.end);
    }
    let nodes = joined_values(source, state, &sequence.items, raw)?;
    let items = nodes_items(state, Vec::new(), &nodes);
    let values = fold_items(state, &items)?;
    let list = add_list(state, &values)?;
    let kind = NodeKind::Expr(Expr::JoinedStr { values: list });
    finish(state, kind, pos, sequence.end)
}

fn repeat_tstring_format_spec(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = parse_tstring_format_spec(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

pub(super) fn parse_tstring_format_spec(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if at(state, pos, TokenKind::TstringMiddle) {
        return add_constant(state, LiteralKind::Str, pos);
    }
    parse_tstring_format_spec_replacement_field(source, state, pos, budget)
}

pub(super) fn parse_tstring_format_spec_replacement_field(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Lbrace) {
        return no_match();
    }
    let found = parse_annotated_rhs(source, state, pos + 1, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    let debug = at(state, value.end, TokenKind::Equal);
    let after_equal = optional(state, value.end, TokenKind::Equal);
    let found = parse_fstring_conversion(source, state, after_equal, budget)?;
    let (conversion, after_bang) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, after_equal),
    };
    let found = parse_tstring_full_format_spec(source, state, after_bang, budget)?;
    let (format, close) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, after_bang),
    };
    if !at(state, close, TokenKind::Rbrace) {
        return no_match();
    }
    let field = Field {
        value: value.value,
        debug,
        conversion,
        format,
    };
    build_field(source, state, pos, close, &field)
}

#[cfg(test)]
mod tests {
    use super::{Parser, TokenKind, format_raw, prepare_format};
    use crate::lexer::tokenize;
    use crate::parser::{parse, start_parser};
    use alloc::format;
    use alloc::vec::Vec;

    fn prepared(source: &str) -> Parser {
        let Ok(tokens) = tokenize(source.as_bytes()) else {
            panic!("lex error");
        };
        let Ok(state) = start_parser(&tokens) else {
            panic!("invalid tokens");
        };
        state
    }

    #[test]
    fn opener_index_starts_at_a_colon_64_tokens_from_the_quote() {
        let sum = "x+".repeat(30);
        let mut short = prepared(&format!("f'{{{sum}x:}}'\n"));
        assert!(short.tokens[63].kind == TokenKind::Colon);
        prepare_format(&mut short, 63);
        assert_eq!(short.openers.capacity(), 0);

        let mut wide = prepared(&format!("f'{{+{sum}x:}}'\n"));
        assert!(wide.tokens[64].kind == TokenKind::Colon);
        assert_eq!(wide.openers.capacity(), 0);
        prepare_format(&mut wide, 64);
        assert_eq!(wide.openers.len(), wide.tokens.len());
        assert_eq!(wide.openers[64], 1);

        let text = format!("f'{}'\nt'{{x:}}'\n", "{x}".repeat(64));
        let mut separate = prepared(&text);
        assert_eq!(raw_flags(&text, &mut separate), [false]);
        assert_eq!(separate.openers.capacity(), 0);
    }

    fn raw_flags(text: &str, state: &mut Parser) -> Vec<bool> {
        let mut flags = Vec::new();
        for pos in 0..state.tokens.len() {
            if state.tokens[pos].kind == TokenKind::Colon {
                prepare_format(state, pos);
                flags.push(format_raw(text.as_bytes(), state, pos));
            }
        }
        flags
    }

    #[test]
    fn nested_format_specs_restore_the_outer_raw_prefix() {
        for (outer, inner, raw) in [
            ("rf", "t", true),
            ("t", "fR", false),
            ("f", "Rt", false),
            ("tr", "f", true),
        ] {
            for count in [0, 22] {
                let pad = "{x}".repeat(count);
                let text = format!("{outer}\"{pad}{{{inner}'{{y:\\\n}}':\\\n}}\"\n");
                let mut state = prepared(&text);
                assert!(state.openers.is_empty());
                assert_eq!(raw_flags(&text, &mut state), [!raw, raw], "{text}");
                assert_eq!(state.openers.is_empty(), count == 0);
            }
        }
    }

    #[test]
    fn thousands_of_empty_and_nonempty_format_specs_are_accepted() {
        let fields = "{x:}{x:0}".repeat(2500);
        for prefix in ["f", "t"] {
            let text = format!("{prefix}'{fields}'\n");
            let Ok(tokens) = tokenize(text.as_bytes()) else {
                panic!("lex error");
            };
            assert!(parse(text.as_bytes(), &tokens).is_ok(), "{prefix}");
        }
    }
}
