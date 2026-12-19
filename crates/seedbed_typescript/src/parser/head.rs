use crate::error::ParseError;
use crate::parser::types::{parse_parameter_list, parse_type_arguments, parse_type_parameters};
use crate::parser::{Delimited, Parser};
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};
use crate::tree::Items;

pub struct ArrowHead {
    pub types: Delimited,
    pub params: Delimited,
    pub arrow: Span,
}

fn arrow_types(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Delimited, ParseError> {
    let types = parse_type_parameters(src, state, pos, depth)?;
    if matches!(state.mode, Mode::Tsx) && !types.items.trailing_comma {
        return Err(ParseError::Miss);
    }
    Ok(types)
}

fn arrow_head_body(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<ArrowHead, ParseError> {
    let types = arrow_types(src, state, pos, depth)?;
    let params = parse_parameter_list(src, state, types.span.stop, depth)?;
    let arrow = state.take(src, params.span.stop, Goal::Normal, TokenKind::Arrow)?;
    Ok(ArrowHead {
        types,
        params,
        arrow,
    })
}

pub fn arrow_head(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<ArrowHead, ParseError> {
    let saved = state.log.checkpoint();
    let result = arrow_head_body(src, state, pos, depth);
    state.attempt(saved, result)
}

pub struct CallHead {
    pub types: Option<Items>,
    pub left: Span,
}

pub(super) fn optional_arguments(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<(usize, Option<Items>), ParseError> {
    match parse_type_arguments(src, state, pos, depth) {
        Ok(args) => Ok((args.span.stop, Some(args.items))),
        Err(ParseError::Miss) => Ok((pos, None)),
        Err(e) => Err(e),
    }
}

fn call_head_body(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<CallHead, ParseError> {
    let (stop, types) = optional_arguments(src, state, pos, depth)?;
    let left = state.take(src, stop, Goal::Normal, TokenKind::LeftParen)?;
    Ok(CallHead { types, left })
}

pub fn call_head(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<CallHead, ParseError> {
    let saved = state.log.checkpoint();
    let result = call_head_body(src, state, pos, depth);
    state.attempt(saved, result)
}
