use alloc::vec::Vec;

use super::action::{add_list, finish, singleton_seq, store_name};
use super::expression::parse_slices;
use super::{
    Memoized, Parser, Sequence, Step, at, descend, first_item, matched, memoized, no_match,
    not_yet, optional,
};
use crate::error::ParseError;
use crate::token::TokenKind;
use crate::tree::{Expr, ExprContext, NodeId, NodeKind};

pub(super) fn parse_star_targets(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = single_star_target(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    star_targets_tuple(source, state, pos, budget)
}

fn single_star_target(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_star_target(source, state, pos, budget)?;
    let Some(hit) = found else {
        return no_match();
    };
    if at(state, hit.end, TokenKind::Comma) {
        return no_match();
    }
    Ok(Some(hit))
}

fn star_targets_tuple(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_star_target(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let sequence = repeat_star_target(source, state, budget, first_item(first.value, first.end))?;
    let end = optional(state, sequence.end, TokenKind::Comma);
    let elts = add_list(state, &sequence.items)?;
    let ctx = ExprContext::Store;
    finish(state, NodeKind::Expr(Expr::Tuple { elts, ctx }), pos, end)
}

fn repeat_star_target(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        if !at(state, sequence.end, TokenKind::Comma) {
            return Ok(sequence);
        }
        let found = parse_star_target(source, state, sequence.end + 1, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

pub(super) fn parse_star_targets_list_seq(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let found = parse_star_target(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let sequence = repeat_star_target(source, state, budget, first_item(first.value, first.end))?;
    let end = optional(state, sequence.end, TokenKind::Comma);
    matched(sequence.items, end)
}

pub(super) fn parse_star_targets_tuple_seq(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let found = star_targets_several(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    star_targets_one_comma(source, state, pos, budget)
}

fn star_targets_several(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let found = parse_star_target(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let sequence = repeat_star_target(source, state, budget, first_item(first.value, first.end))?;
    if sequence.end == first.end {
        return no_match();
    }
    let end = optional(state, sequence.end, TokenKind::Comma);
    matched(sequence.items, end)
}

fn star_targets_one_comma(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let found = parse_star_target(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    if !at(state, first.end, TokenKind::Comma) {
        return no_match();
    }
    matched(singleton_seq(first.value), first.end + 1)
}

pub(super) fn parse_star_target(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    memoized(source, state, pos, budget, Memoized::StarTarget)
}

pub(super) fn star_target_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = starred_target(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_target_with_star_atom(source, state, pos, budget)
}

fn starred_target(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Star) || at(state, pos + 1, TokenKind::Star) {
        return no_match();
    }
    let found = parse_star_target(source, state, pos + 1, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    let kind = NodeKind::Expr(Expr::Starred {
        value: value.value,
        ctx: ExprContext::Store,
    });
    finish(state, kind, pos, value.end)
}

pub(super) fn parse_target_with_star_atom(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    memoized(source, state, pos, budget, Memoized::TargetWithStarAtom)
}

pub(super) fn target_with_star_atom_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = attribute_target(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = subscript_target(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_star_atom(source, state, pos, budget)
}

fn attribute_target(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_t_primary(source, state, pos, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    if !at(state, value.end, TokenKind::Dot) || !at(state, value.end + 1, TokenKind::Name) {
        return no_match();
    }
    let lookahead = parse_t_lookahead(source, state, value.end + 2, budget)?;
    if lookahead.is_some() {
        return no_match();
    }
    let attr = state.tokens[value.end + 1].range;
    let kind = NodeKind::Expr(Expr::Attribute {
        value: value.value,
        attr,
        ctx: ExprContext::Store,
    });
    finish(state, kind, pos, value.end + 2)
}

fn subscript_target(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_t_primary(source, state, pos, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    if !at(state, value.end, TokenKind::Lsqb) {
        return no_match();
    }
    let found = parse_slices(source, state, value.end + 1, budget)?;
    let Some(slice) = found else {
        return no_match();
    };
    if !at(state, slice.end, TokenKind::Rsqb) {
        return no_match();
    }
    let lookahead = parse_t_lookahead(source, state, slice.end + 1, budget)?;
    if lookahead.is_some() {
        return no_match();
    }
    let kind = NodeKind::Expr(Expr::Subscript {
        value: value.value,
        slice: slice.value,
        ctx: ExprContext::Store,
    });
    finish(state, kind, pos, slice.end + 1)
}

pub(super) fn parse_star_atom(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if at(state, pos, TokenKind::Name) {
        let name = store_name(state, pos)?;
        return matched(name, pos + 1);
    }
    let found = parenthesized_target(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = tuple_target(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    list_target(source, state, pos, budget)
}

fn parenthesized_target(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = parse_target_with_star_atom(source, state, pos + 1, budget)?;
    let Some(inner) = found else {
        return no_match();
    };
    if !at(state, inner.end, TokenKind::Rpar) {
        return no_match();
    }
    matched(inner.value, inner.end + 1)
}

fn tuple_target(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = parse_star_targets_tuple_seq(source, state, pos + 1, budget)?;
    let (items, end) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (Vec::new(), pos + 1),
    };
    if !at(state, end, TokenKind::Rpar) {
        return no_match();
    }
    let elts = add_list(state, &items)?;
    let ctx = ExprContext::Store;
    finish(
        state,
        NodeKind::Expr(Expr::Tuple { elts, ctx }),
        pos,
        end + 1,
    )
}

fn list_target(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Lsqb) {
        return no_match();
    }
    let found = parse_star_targets_list_seq(source, state, pos + 1, budget)?;
    let (items, end) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (Vec::new(), pos + 1),
    };
    if !at(state, end, TokenKind::Rsqb) {
        return no_match();
    }
    let elts = add_list(state, &items)?;
    let ctx = ExprContext::Store;
    finish(
        state,
        NodeKind::Expr(Expr::List { elts, ctx }),
        pos,
        end + 1,
    )
}

pub(super) fn parse_single_target(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_single_subscript_attribute_target(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_t_primary(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_t_lookahead(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_del_targets(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_del_target(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}

pub(super) fn parse_del_t_atom(
    _source: &[u8],
    _state: &mut Parser,
    _pos: usize,
    _budget: usize,
) -> Step<NodeId> {
    not_yet()
}
