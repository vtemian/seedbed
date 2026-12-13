use alloc::vec::Vec;

use super::action::{add_list, finish};
use super::expression::parse_disjunction;
use super::target::parse_star_targets;
use super::{Parser, Sequence, Step, at, descend, matched, no_match};
use crate::error::ParseError;
use crate::token::TokenKind;
use crate::tree::{Comprehension, NodeId, NodeKind};

pub(super) fn parse_for_if_clauses(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let empty = Sequence {
        items: Vec::new(),
        end: pos,
    };
    let sequence = repeat_for_if_clause(source, state, budget, empty)?;
    if sequence.end == pos {
        return no_match();
    }
    matched(sequence.items, sequence.end)
}

fn repeat_for_if_clause(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = parse_for_if_clause(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

pub(super) fn parse_for_if_clause(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if at(state, pos, TokenKind::KwAsync) {
        if !at(state, pos + 1, TokenKind::KwFor) {
            return no_match();
        }
        return clause_after_for(source, state, pos, budget, 1);
    }
    if !at(state, pos, TokenKind::KwFor) {
        return no_match();
    }
    clause_after_for(source, state, pos, budget, 0)
}

fn clause_after_for(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    is_async: u32,
) -> Step<NodeId> {
    let target_pos = if is_async == 1 { pos + 2 } else { pos + 1 };
    let found = parse_star_targets(source, state, target_pos, budget)?;
    let Some(target) = found else {
        return no_match();
    };
    if !at(state, target.end, TokenKind::KwIn) {
        return no_match();
    }
    let found = parse_disjunction(source, state, target.end + 1, budget)?;
    let Some(iter) = found else {
        return no_match();
    };
    let empty = Sequence {
        items: Vec::new(),
        end: iter.end,
    };
    let conditions = repeat_if_condition(source, state, budget, empty)?;
    let ifs = add_list(state, &conditions.items)?;
    let kind = NodeKind::Comprehension(Comprehension {
        target: target.value,
        iter: iter.value,
        ifs,
        is_async,
    });
    finish(state, kind, pos, conditions.end)
}

fn repeat_if_condition(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        if !at(state, sequence.end, TokenKind::KwIf) {
            return Ok(sequence);
        }
        let found = parse_disjunction(source, state, sequence.end + 1, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}
