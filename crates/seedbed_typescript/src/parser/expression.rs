use crate::error::{ParseError, cut};
use crate::parser::binary::parse_shift;
use crate::parser::head::arrow_head;
use crate::parser::{Parsed, Parser};
use crate::text::Span;
use crate::tree::NodeKind;

pub fn parse_expression(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    parse_assignment_expression(src, state, pos, depth - 1)
}

pub fn parse_assignment_expression(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let remaining = depth - 1;
    match parse_arrow_function(src, state, pos, remaining) {
        Err(ParseError::Miss) => parse_conditional_expression(src, state, pos, remaining),
        result => result,
    }
}

pub fn parse_arrow_function(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let remaining = depth - 1;
    let head = arrow_head(src, state, pos, remaining)?;
    let start = head.arrow.stop;
    let body = cut(parse_concise_body(src, state, start, remaining), start)?;
    let arrow = state.node(head.arrow, NodeKind::EqualsGreaterThanToken)?;
    let span = Span {
        start: head.types.span.start,
        stop: body.span.stop,
    };
    state.node(
        span,
        NodeKind::ArrowFunction {
            types: head.types.items,
            params: head.params.items,
            arrow: arrow.id,
            body: body.id,
        },
    )
}

pub fn parse_concise_body(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    parse_assignment_expression(src, state, pos, depth - 1)
}

pub fn parse_conditional_expression(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    parse_shift(src, state, pos, depth - 1)
}
