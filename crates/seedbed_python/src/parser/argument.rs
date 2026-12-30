use alloc::vec::Vec;

use super::action::{finish, seq_extend};
use super::expression::{parse_assignment_expression, parse_expression};
use super::{
    Hit, Parser, Separated, Step, at, descend, first_item, matched, no_match, repeat_separated,
};
use crate::error::ParseError;
use crate::token::TokenKind;
use crate::tree::{Expr, ExprContext, Keyword, NodeId, NodeKind};

#[derive(Clone, Copy)]
enum KeywordItem {
    OrStarred,
    OrDoubleStarred,
}

struct KeywordGather {
    starred: Vec<NodeId>,
    keywords: Vec<NodeId>,
    end: usize,
}

pub(super) fn parse_args(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Vec<NodeId>, Vec<NodeId>)> {
    let budget = descend(state, pos, budget)?;
    let found = positional_arguments(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_kwargs(source, state, pos, budget)
}

fn positional_arguments(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Vec<NodeId>, Vec<NodeId>)> {
    let found = argument_item(source, state, pos, budget)?;
    let Some(first) = found else {
        return no_match();
    };
    let sequence = repeat_separated(
        source,
        state,
        budget,
        Separated::CommaArgument,
        first_item(first.value, first.end),
    )?;
    let found = trailing_keywords(source, state, sequence.end, budget)?;
    match found {
        Some(hit) => {
            let (starred, keywords) = hit.value;
            matched((seq_extend(sequence.items, &starred), keywords), hit.end)
        }
        None => matched((sequence.items, Vec::new()), sequence.end),
    }
}

fn trailing_keywords(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Vec<NodeId>, Vec<NodeId>)> {
    if !at(state, pos, TokenKind::Comma) {
        return no_match();
    }
    parse_kwargs(source, state, pos + 1, budget)
}

pub(super) fn keyword_argument(state: &Parser, pos: usize, budget: usize) -> bool {
    budget > 32 && at(state, pos, TokenKind::Name) && at(state, pos + 1, TokenKind::Equal)
}

pub(super) fn argument_item(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if keyword_argument(state, pos, budget) {
        return no_match();
    }
    let found = parse_starred_expression(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = named_or_plain_expression(source, state, pos, budget)?;
    let Some(hit) = found else {
        return no_match();
    };
    if at(state, hit.end, TokenKind::Equal) {
        return no_match();
    }
    Ok(Some(hit))
}

fn named_or_plain_expression(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_assignment_expression(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_expression(source, state, pos, budget)?;
    let Some(hit) = found else {
        return no_match();
    };
    if at(state, hit.end, TokenKind::ColonEqual) {
        return no_match();
    }
    Ok(Some(hit))
}

pub(super) fn parse_kwargs(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Vec<NodeId>, Vec<NodeId>)> {
    let budget = descend(state, pos, budget)?;
    starred_then_double_starred(source, state, pos, budget)
}

fn keywords_only(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    which: KeywordItem,
) -> Step<(Vec<NodeId>, Vec<NodeId>)> {
    let found = keyword_gather(source, state, pos, budget, which)?;
    match found {
        Some(hit) => matched((hit.value.starred, hit.value.keywords), hit.end),
        None => no_match(),
    }
}

fn starred_then_double_starred(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<(Vec<NodeId>, Vec<NodeId>)> {
    let found = keyword_gather(source, state, pos, budget, KeywordItem::OrStarred)?;
    let Some(first) = found else {
        return keywords_only(source, state, pos, budget, KeywordItem::OrDoubleStarred);
    };
    double_starred_after(source, state, budget, first)
}

fn double_starred_after(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    first: Hit<KeywordGather>,
) -> Step<(Vec<NodeId>, Vec<NodeId>)> {
    if !at(state, first.end, TokenKind::Comma) {
        return matched((first.value.starred, first.value.keywords), first.end);
    }
    let found = keyword_gather(
        source,
        state,
        first.end + 1,
        budget,
        KeywordItem::OrDoubleStarred,
    )?;
    let Some(second) = found else {
        return matched((first.value.starred, first.value.keywords), first.end);
    };
    let starred = seq_extend(first.value.starred, &second.value.starred);
    let keywords = seq_extend(first.value.keywords, &second.value.keywords);
    matched((starred, keywords), second.end)
}

fn keyword_gather(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    which: KeywordItem,
) -> Step<KeywordGather> {
    let found = keyword_item(source, state, pos, budget, which)?;
    let Some(first) = found else {
        return no_match();
    };
    let empty = KeywordGather {
        starred: Vec::new(),
        keywords: Vec::new(),
        end: pos,
    };
    let sequence = add_keyword_item(state, empty, pos, first.value, first.end);
    let sequence = repeat_keywords(source, state, budget, which, sequence)?;
    let end = sequence.end;
    matched(sequence, end)
}

fn repeat_keywords(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    which: KeywordItem,
    sequence: KeywordGather,
) -> Result<KeywordGather, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = comma_keyword_item(source, state, sequence.end, budget, which)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                let item_pos = sequence.end + 1;
                sequence = add_keyword_item(state, sequence, item_pos, hit.value, hit.end);
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

fn comma_keyword_item(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    which: KeywordItem,
) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Comma) {
        return no_match();
    }
    keyword_item(source, state, pos + 1, budget, which)
}

fn add_keyword_item(
    state: &Parser,
    sequence: KeywordGather,
    item_pos: usize,
    value: NodeId,
    end: usize,
) -> KeywordGather {
    let mut sequence = sequence;
    if at(state, item_pos, TokenKind::Star) {
        sequence.starred.push(value);
    } else {
        sequence.keywords.push(value);
    }
    sequence.end = end;
    sequence
}

fn keyword_item(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    which: KeywordItem,
) -> Step<NodeId> {
    match which {
        KeywordItem::OrStarred => parse_kwarg_or_starred(source, state, pos, budget),
        KeywordItem::OrDoubleStarred => parse_kwarg_or_double_starred(source, state, pos, budget),
    }
}

pub(super) fn parse_starred_expression(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Star) {
        return no_match();
    }
    let found = parse_expression(source, state, pos + 1, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    let kind = NodeKind::Expr(Expr::Starred {
        value: value.value,
        ctx: ExprContext::Load,
    });
    finish(state, kind, pos, value.end)
}

pub(super) fn parse_kwarg_or_starred(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = named_keyword(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_starred_expression(source, state, pos, budget)
}

pub(super) fn parse_kwarg_or_double_starred(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = named_keyword(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    if !at(state, pos, TokenKind::DoubleStar) {
        return no_match();
    }
    let found = parse_expression(source, state, pos + 1, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    let kind = NodeKind::Keyword(Keyword {
        arg: None,
        value: value.value,
    });
    finish(state, kind, pos, value.end)
}

fn named_keyword(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::Name) || !at(state, pos + 1, TokenKind::Equal) {
        return no_match();
    }
    let found = parse_expression(source, state, pos + 2, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    let arg = super::token_at(state, pos).range;
    let kind = NodeKind::Keyword(Keyword {
        arg: Some(arg),
        value: value.value,
    });
    finish(state, kind, pos, value.end)
}
