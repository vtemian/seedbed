use alloc::vec::Vec;

use super::action::{
    ArgumentParts, add_annotated_arg, empty_parts, make_arguments, name_default_pair,
    slash_with_default, star_etc,
};
use super::expression::{parse_expression, parse_star_expression};
use super::{
    NameDefaultPair, Parser, Sequence, SlashWithDefault, StarEtc, Step, at, descend, matched,
    no_match,
};
use crate::error::ParseError;
use crate::token::TokenKind;
use crate::tree::NodeId;

#[derive(Clone, Copy)]
enum Follow {
    Comma,
    Rpar,
}

impl Follow {
    fn width(self) -> usize {
        match self {
            Self::Comma => 1,
            Self::Rpar => 0,
        }
    }
}

#[derive(Clone, Copy)]
enum Annotation {
    Plain,
    Star,
}

fn follows(state: &Parser, pos: usize, follow: Follow) -> bool {
    match follow {
        Follow::Comma => at(state, pos, TokenKind::Comma),
        Follow::Rpar => at(state, pos, TokenKind::Rpar),
    }
}

struct PairSequence {
    items: Vec<NameDefaultPair>,
    end: usize,
}

struct StarTail {
    star_etc: Option<StarEtc>,
    end: usize,
}

struct ParametersTail {
    names_with_default: Vec<NameDefaultPair>,
    star_etc: Option<StarEtc>,
    end: usize,
}

pub(super) fn parse_params(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    parse_parameters(source, state, pos, budget)
}

pub(super) fn parse_parameters(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    parameters_body(source, state, pos, budget)
}

fn parameters_body(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if budget <= 64 {
        return parameters_full(source, state, pos, budget);
    }
    let inner = budget - 1;
    let empty = Sequence {
        items: Vec::new(),
        end: pos,
    };
    let plain = repeat_param_no_default(source, state, inner, empty)?;
    if at(state, plain.end, TokenKind::Slash) {
        return parameters_full(source, state, pos, budget);
    }
    let empty = PairSequence {
        items: Vec::new(),
        end: plain.end,
    };
    let defaulted = repeat_param_with_default(source, state, inner, empty)?;
    if defaulted.end == pos || at(state, defaulted.end, TokenKind::Slash) {
        return parameters_full(source, state, pos, budget);
    }
    shared_end(source, state, pos, budget, (plain, defaulted))
}

fn shared_end(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    prefix: (Sequence, PairSequence),
) -> Step<NodeId> {
    let (plain, defaulted) = prefix;
    let star = optional_star_etc(source, state, defaulted.end, budget)?;
    let parts = ArgumentParts {
        slash_without_default: Vec::new(),
        slash_with_default: None,
        plain_names: plain.items,
        names_with_default: defaulted.items,
        star_etc: star.star_etc,
    };
    finish_parameters(state, parts, pos, star.end)
}

fn parameters_full(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = slash_no_default_parameters(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = slash_with_default_parameters(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = plain_parameters(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = defaulted_parameters(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    star_parameters(source, state, pos, budget)
}

fn slash_no_default_parameters(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_slash_no_default(source, state, pos, budget)?;
    let Some(slash) = found else {
        return no_match();
    };
    let empty = Sequence {
        items: Vec::new(),
        end: slash.end,
    };
    let plain = repeat_param_no_default(source, state, budget, empty)?;
    let tail = parameters_tail(source, state, plain.end, budget)?;
    let parts = ArgumentParts {
        slash_without_default: slash.value,
        slash_with_default: None,
        plain_names: plain.items,
        names_with_default: tail.names_with_default,
        star_etc: tail.star_etc,
    };
    finish_parameters(state, parts, pos, tail.end)
}

fn slash_with_default_parameters(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_slash_with_default(source, state, pos, budget)?;
    let Some(slash) = found else {
        return no_match();
    };
    let tail = parameters_tail(source, state, slash.end, budget)?;
    let parts = ArgumentParts {
        slash_without_default: Vec::new(),
        slash_with_default: Some(slash.value),
        plain_names: Vec::new(),
        names_with_default: tail.names_with_default,
        star_etc: tail.star_etc,
    };
    finish_parameters(state, parts, pos, tail.end)
}

fn plain_parameters(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let empty = Sequence {
        items: Vec::new(),
        end: pos,
    };
    let plain = repeat_param_no_default(source, state, budget, empty)?;
    if plain.end == pos {
        return no_match();
    }
    let tail = parameters_tail(source, state, plain.end, budget)?;
    let parts = ArgumentParts {
        slash_without_default: Vec::new(),
        slash_with_default: None,
        plain_names: plain.items,
        names_with_default: tail.names_with_default,
        star_etc: tail.star_etc,
    };
    finish_parameters(state, parts, pos, tail.end)
}

fn defaulted_parameters(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let empty = PairSequence {
        items: Vec::new(),
        end: pos,
    };
    let defaulted = repeat_param_with_default(source, state, budget, empty)?;
    if defaulted.end == pos {
        return no_match();
    }
    let star = optional_star_etc(source, state, defaulted.end, budget)?;
    let parts = ArgumentParts {
        slash_without_default: Vec::new(),
        slash_with_default: None,
        plain_names: Vec::new(),
        names_with_default: defaulted.items,
        star_etc: star.star_etc,
    };
    finish_parameters(state, parts, pos, star.end)
}

fn star_parameters(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    let found = parse_star_etc(source, state, pos, budget)?;
    let Some(star) = found else {
        return no_match();
    };
    let mut parts = empty_parts();
    parts.star_etc = Some(star.value);
    finish_parameters(state, parts, pos, star.end)
}

fn finish_parameters(
    state: &mut Parser,
    parts: ArgumentParts,
    start: usize,
    end: usize,
) -> Step<NodeId> {
    let node = make_arguments(state, parts, start, end)?;
    matched(node, end)
}

fn parameters_tail(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Result<ParametersTail, ParseError> {
    let empty = PairSequence {
        items: Vec::new(),
        end: pos,
    };
    let defaulted = repeat_param_with_default(source, state, budget, empty)?;
    let star = optional_star_etc(source, state, defaulted.end, budget)?;
    Ok(ParametersTail {
        names_with_default: defaulted.items,
        star_etc: star.star_etc,
        end: star.end,
    })
}

fn optional_star_etc(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Result<StarTail, ParseError> {
    let found = parse_star_etc(source, state, pos, budget)?;
    match found {
        Some(hit) => Ok(StarTail {
            star_etc: Some(hit.value),
            end: hit.end,
        }),
        None => Ok(StarTail {
            star_etc: None,
            end: pos,
        }),
    }
}

fn repeat_param_no_default(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = parse_param_no_default(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

fn repeat_param_with_default(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: PairSequence,
) -> Result<PairSequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = parse_param_with_default(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

fn repeat_param_maybe_default(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: PairSequence,
) -> Result<PairSequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = parse_param_maybe_default(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                sequence.items.push(hit.value);
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}

pub(super) fn parse_slash_no_default(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let found = slash_no_default_then(source, state, pos, budget, Follow::Comma)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    slash_no_default_then(source, state, pos, budget, Follow::Rpar)
}

fn slash_no_default_then(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    follow: Follow,
) -> Step<Vec<NodeId>> {
    let empty = Sequence {
        items: Vec::new(),
        end: pos,
    };
    let plain = repeat_param_no_default(source, state, budget, empty)?;
    if plain.end == pos || !at(state, plain.end, TokenKind::Slash) {
        return no_match();
    }
    if !follows(state, plain.end + 1, follow) {
        return no_match();
    }
    matched(plain.items, plain.end + 1 + follow.width())
}

pub(super) fn parse_slash_with_default(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<SlashWithDefault> {
    let budget = descend(state, pos, budget)?;
    let found = slash_with_default_then(source, state, pos, budget, Follow::Comma)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    slash_with_default_then(source, state, pos, budget, Follow::Rpar)
}

fn slash_with_default_then(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    follow: Follow,
) -> Step<SlashWithDefault> {
    let empty = Sequence {
        items: Vec::new(),
        end: pos,
    };
    let plain = repeat_param_no_default(source, state, budget, empty)?;
    let none = PairSequence {
        items: Vec::new(),
        end: plain.end,
    };
    let defaulted = repeat_param_with_default(source, state, budget, none)?;
    if defaulted.end == plain.end || !at(state, defaulted.end, TokenKind::Slash) {
        return no_match();
    }
    if !follows(state, defaulted.end + 1, follow) {
        return no_match();
    }
    let value = slash_with_default(plain.items, defaulted.items);
    matched(value, defaulted.end + 1 + follow.width())
}

pub(super) fn parse_star_etc(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<StarEtc> {
    let budget = descend(state, pos, budget)?;
    let found = star_with_name(source, state, pos, budget, Annotation::Plain)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = star_with_name(source, state, pos, budget, Annotation::Star)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = star_without_name(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    let found = parse_kwds(source, state, pos, budget)?;
    let Some(kwds) = found else {
        return no_match();
    };
    matched(star_etc(None, Vec::new(), Some(kwds.value)), kwds.end)
}

fn star_with_name(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    annotation: Annotation,
) -> Step<StarEtc> {
    if !at(state, pos, TokenKind::Star) {
        return no_match();
    }
    let found = parse_vararg(source, state, pos + 1, budget, annotation)?;
    let Some(vararg) = found else {
        return no_match();
    };
    let empty = PairSequence {
        items: Vec::new(),
        end: vararg.end,
    };
    let keywords = repeat_param_maybe_default(source, state, budget, empty)?;
    let kwds = optional_kwds(source, state, keywords.end, budget)?;
    let value = star_etc(Some(vararg.value), keywords.items, kwds.0);
    matched(value, kwds.1)
}

fn parse_vararg(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    annotation: Annotation,
) -> Step<NodeId> {
    match annotation {
        Annotation::Plain => parse_param_no_default(source, state, pos, budget),
        Annotation::Star => parse_param_no_default_star_annotation(source, state, pos, budget),
    }
}

fn star_without_name(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<StarEtc> {
    if !at(state, pos, TokenKind::Star) || !at(state, pos + 1, TokenKind::Comma) {
        return no_match();
    }
    let empty = PairSequence {
        items: Vec::new(),
        end: pos + 2,
    };
    let keywords = repeat_param_maybe_default(source, state, budget, empty)?;
    if keywords.end == pos + 2 {
        return no_match();
    }
    let kwds = optional_kwds(source, state, keywords.end, budget)?;
    matched(star_etc(None, keywords.items, kwds.0), kwds.1)
}

fn optional_kwds(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Result<(Option<NodeId>, usize), ParseError> {
    let found = parse_kwds(source, state, pos, budget)?;
    match found {
        Some(hit) => Ok((Some(hit.value), hit.end)),
        None => Ok((None, pos)),
    }
}

pub(super) fn parse_kwds(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::DoubleStar) {
        return no_match();
    }
    parse_param_no_default(source, state, pos + 1, budget)
}

pub(super) fn parse_param_no_default(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = param_then(source, state, pos, budget, Follow::Comma)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    param_then(source, state, pos, budget, Follow::Rpar)
}

pub(super) fn parse_param_no_default_star_annotation(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = star_param_then(source, state, pos, budget, Follow::Comma)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    star_param_then(source, state, pos, budget, Follow::Rpar)
}

fn param_then(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    follow: Follow,
) -> Step<NodeId> {
    let found = parse_param(source, state, pos, budget)?;
    let Some(param) = found else {
        return no_match();
    };
    if !follows(state, param.end, follow) {
        return no_match();
    }
    matched(param.value, param.end + follow.width())
}

fn star_param_then(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    follow: Follow,
) -> Step<NodeId> {
    let found = parse_param_star_annotation(source, state, pos, budget)?;
    let Some(param) = found else {
        return no_match();
    };
    if !follows(state, param.end, follow) {
        return no_match();
    }
    matched(param.value, param.end + follow.width())
}

pub(super) fn parse_param_with_default(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NameDefaultPair> {
    let budget = descend(state, pos, budget)?;
    let found = param_default_then(source, state, pos, budget, Follow::Comma)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    param_default_then(source, state, pos, budget, Follow::Rpar)
}

fn param_default_then(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    follow: Follow,
) -> Step<NameDefaultPair> {
    let found = parse_param(source, state, pos, budget)?;
    let Some(param) = found else {
        return no_match();
    };
    let found = parse_default(source, state, param.end, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    if !follows(state, value.end, follow) {
        return no_match();
    }
    let pair = name_default_pair(param.value, Some(value.value));
    matched(pair, value.end + follow.width())
}

pub(super) fn parse_param_maybe_default(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NameDefaultPair> {
    let budget = descend(state, pos, budget)?;
    let found = param_maybe_default_then(source, state, pos, budget, Follow::Comma)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    param_maybe_default_then(source, state, pos, budget, Follow::Rpar)
}

fn param_maybe_default_then(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
    follow: Follow,
) -> Step<NameDefaultPair> {
    let found = parse_param(source, state, pos, budget)?;
    let Some(param) = found else {
        return no_match();
    };
    let found = parse_default(source, state, param.end, budget)?;
    let (value, end) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, param.end),
    };
    if !follows(state, end, follow) {
        return no_match();
    }
    matched(name_default_pair(param.value, value), end + follow.width())
}

pub(super) fn parse_param(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Name) {
        return no_match();
    }
    let found = parse_annotation(source, state, pos + 1, budget)?;
    let (annotation, end) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, pos + 1),
    };
    add_annotated_arg(state, pos, annotation, end)
}

pub(super) fn parse_param_star_annotation(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Name) {
        return no_match();
    }
    let found = parse_star_annotation(source, state, pos + 1, budget)?;
    let Some(annotation) = found else {
        return no_match();
    };
    add_annotated_arg(state, pos, Some(annotation.value), annotation.end)
}

pub(super) fn parse_annotation(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Colon) {
        return no_match();
    }
    parse_expression(source, state, pos + 1, budget)
}

pub(super) fn parse_star_annotation(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Colon) {
        return no_match();
    }
    parse_star_expression(source, state, pos + 1, budget)
}

pub(super) fn parse_default(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Equal) {
        return no_match();
    }
    parse_expression(source, state, pos + 1, budget)
}
