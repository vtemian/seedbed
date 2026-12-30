use alloc::vec::Vec;

use super::action::{add_list, add_name, finish, singleton_seq, store_name};
use super::expression::{parse_arguments, parse_atom, parse_genexp, parse_slices};
use super::{
    Memoized, Parser, Sequence, Step, at, descend, first_item, left_recursive, matched, memoized,
    no_match, optional,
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

fn bare_name(state: &Parser, pos: usize, budget: usize) -> bool {
    budget > 32
        && at(state, pos, TokenKind::Name)
        && super::stop_growth(state, Memoized::Primary, pos, pos + 1)
}

pub(super) fn parse_star_target(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if bare_name(state, pos, budget) {
        return parse_star_atom(source, state, pos, budget);
    }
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
    let found = attribute_target(source, state, pos, budget, ExprContext::Store)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = subscript_target(source, state, pos, budget, ExprContext::Store)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_star_atom(source, state, pos, budget)
}

fn attribute_target(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    ctx: ExprContext,
) -> Step<NodeId> {
    let found = parse_t_primary(source, state, pos, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    if !at(state, value.end, TokenKind::Dot) || !at(state, value.end + 1, TokenKind::Name) {
        return no_match();
    }
    if followed_by_lookahead(source, state, value.end + 2, budget)? {
        return no_match();
    }
    let attr = super::token_at(state, value.end + 1).range;
    let kind = NodeKind::Expr(Expr::Attribute {
        value: value.value,
        attr,
        ctx,
    });
    finish(state, kind, pos, value.end + 2)
}

fn subscript_target(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    ctx: ExprContext,
) -> Step<NodeId> {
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
    if followed_by_lookahead(source, state, slice.end + 1, budget)? {
        return no_match();
    }
    let kind = NodeKind::Expr(Expr::Subscript {
        value: value.value,
        slice: slice.value,
        ctx,
    });
    finish(state, kind, pos, slice.end + 1)
}

fn followed_by_lookahead(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Result<bool, ParseError> {
    let found = parse_t_lookahead(source, state, pos, budget)?;
    Ok(found.is_some())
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
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_single_subscript_attribute_target(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    if at(state, pos, TokenKind::Name) {
        let name = store_name(state, pos)?;
        return matched(name, pos + 1);
    }
    single_target_group(source, state, pos, budget)
}

fn single_target_group(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = parse_single_target(source, state, pos + 1, budget)?;
    let Some(inner) = found else {
        return no_match();
    };
    if !at(state, inner.end, TokenKind::Rpar) {
        return no_match();
    }
    matched(inner.value, inner.end + 1)
}

pub(super) fn parse_single_subscript_attribute_target(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if bare_name(state, pos, budget) {
        return no_match();
    }
    let found = attribute_target(source, state, pos, budget, ExprContext::Store)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    subscript_target(source, state, pos, budget, ExprContext::Store)
}

pub(super) fn parse_t_primary(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    left_recursive(source, state, pos, budget, Memoized::TPrimary)
}

pub(super) fn t_primary_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = t_primary_attribute(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = t_primary_subscript(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = t_primary_generator(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = t_primary_call(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    t_primary_atom(source, state, pos, budget)
}

fn t_primary_attribute(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_t_primary(source, state, pos, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    if !at(state, value.end, TokenKind::Dot) || !at(state, value.end + 1, TokenKind::Name) {
        return no_match();
    }
    if !followed_by_lookahead(source, state, value.end + 2, budget)? {
        return no_match();
    }
    let attr = super::token_at(state, value.end + 1).range;
    let kind = NodeKind::Expr(Expr::Attribute {
        value: value.value,
        attr,
        ctx: ExprContext::Load,
    });
    finish(state, kind, pos, value.end + 2)
}

fn t_primary_subscript(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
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
    if !followed_by_lookahead(source, state, slice.end + 1, budget)? {
        return no_match();
    }
    let kind = NodeKind::Expr(Expr::Subscript {
        value: value.value,
        slice: slice.value,
        ctx: ExprContext::Load,
    });
    finish(state, kind, pos, slice.end + 1)
}

fn t_primary_generator(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_t_primary(source, state, pos, budget)?;
    let Some(func) = found else {
        return no_match();
    };
    let found = parse_genexp(source, state, func.end, budget)?;
    let Some(generator) = found else {
        return no_match();
    };
    if !followed_by_lookahead(source, state, generator.end, budget)? {
        return no_match();
    }
    let args = add_list(state, &singleton_seq(generator.value))?;
    let keywords = add_list(state, &Vec::new())?;
    let kind = NodeKind::Expr(Expr::Call {
        func: func.value,
        args,
        keywords,
    });
    finish(state, kind, pos, generator.end)
}

fn t_primary_call(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_t_primary(source, state, pos, budget)?;
    let Some(func) = found else {
        return no_match();
    };
    if !at(state, func.end, TokenKind::Lpar) {
        return no_match();
    }
    let found = parse_arguments(source, state, func.end + 1, budget)?;
    let (args, keywords, after) = match found {
        Some(hit) => (hit.value.0, hit.value.1, hit.end),
        None => (Vec::new(), Vec::new(), func.end + 1),
    };
    if !at(state, after, TokenKind::Rpar) {
        return no_match();
    }
    if !followed_by_lookahead(source, state, after + 1, budget)? {
        return no_match();
    }
    let args = add_list(state, &args)?;
    let keywords = add_list(state, &keywords)?;
    let kind = NodeKind::Expr(Expr::Call {
        func: func.value,
        args,
        keywords,
    });
    finish(state, kind, pos, after + 1)
}

pub(super) fn t_primary_atom(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_atom(source, state, pos, budget)?;
    let Some(hit) = found else {
        return no_match();
    };
    if !followed_by_lookahead(source, state, hit.end, budget)? {
        return no_match();
    }
    Ok(Some(hit))
}

pub(super) fn parse_t_lookahead(
    _source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<()> {
    descend(state, pos, budget)?;
    if at(state, pos, TokenKind::Lpar)
        || at(state, pos, TokenKind::Lsqb)
        || at(state, pos, TokenKind::Dot)
    {
        return matched((), pos + 1);
    }
    no_match()
}

pub(super) fn parse_del_targets(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let found = parse_del_target(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let sequence = repeat_del_target(source, state, budget, first_item(first.value, first.end))?;
    let end = optional(state, sequence.end, TokenKind::Comma);
    matched(sequence.items, end)
}

fn repeat_del_target(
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
        let found = parse_del_target(source, state, sequence.end + 1, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

pub(super) fn parse_del_target(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    memoized(source, state, pos, budget, Memoized::DelTarget)
}

pub(super) fn del_target_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = attribute_target(source, state, pos, budget, ExprContext::Del)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = subscript_target(source, state, pos, budget, ExprContext::Del)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_del_t_atom(source, state, pos, budget)
}

pub(super) fn parse_del_t_atom(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if at(state, pos, TokenKind::Name) {
        let name = add_name(state, ExprContext::Del, pos)?;
        return matched(name, pos + 1);
    }
    let found = del_parenthesized(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = del_tuple(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    del_list(source, state, pos, budget)
}

fn del_parenthesized(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = parse_del_target(source, state, pos + 1, budget)?;
    let Some(inner) = found else {
        return no_match();
    };
    if !at(state, inner.end, TokenKind::Rpar) {
        return no_match();
    }
    matched(inner.value, inner.end + 1)
}

fn del_tuple(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Lpar) {
        return no_match();
    }
    let found = parse_del_targets(source, state, pos + 1, budget)?;
    let (items, end) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (Vec::new(), pos + 1),
    };
    if !at(state, end, TokenKind::Rpar) {
        return no_match();
    }
    let elts = add_list(state, &items)?;
    let ctx = ExprContext::Del;
    finish(
        state,
        NodeKind::Expr(Expr::Tuple { elts, ctx }),
        pos,
        end + 1,
    )
}

fn del_list(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Lsqb) {
        return no_match();
    }
    let found = parse_del_targets(source, state, pos + 1, budget)?;
    let (items, end) = match found {
        Some(hit) => (hit.value, hit.end),
        None => (Vec::new(), pos + 1),
    };
    if !at(state, end, TokenKind::Rsqb) {
        return no_match();
    }
    let elts = add_list(state, &items)?;
    let ctx = ExprContext::Del;
    finish(
        state,
        NodeKind::Expr(Expr::List { elts, ctx }),
        pos,
        end + 1,
    )
}
