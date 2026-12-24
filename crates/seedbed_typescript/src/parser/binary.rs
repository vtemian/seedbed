use crate::error::{ParseError, cut};
use crate::parser::postfix::parse_left_hand_side;
use crate::parser::{Parsed, Parser};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use crate::tree::NodeKind;

#[derive(Clone, Copy)]
enum Level {
    Shift,
    Multiplicative,
}

fn operand(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
    level: Level,
) -> Result<Parsed, ParseError> {
    match level {
        Level::Shift => parse_multiplicative(src, state, pos, depth),
        Level::Multiplicative => parse_left_hand_side(src, state, pos, depth),
    }
}

fn operator(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    level: Level,
) -> Result<Parsed, ParseError> {
    let (symbol, kind) = match level {
        Level::Shift => (TokenKind::RightShift, NodeKind::GreaterThanGreaterThanToken),
        Level::Multiplicative => (TokenKind::Slash, NodeKind::SlashToken),
    };
    let span = state.take(src, pos, Goal::Normal, symbol)?;
    state.node(span, kind)
}

fn chain(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
    level: Level,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let remaining = depth - 1;
    let mut left = operand(src, state, pos, remaining, level)?;
    loop {
        let op = match operator(src, state, left.span.stop, level) {
            Ok(op) => op,
            Err(ParseError::Miss) => return Ok(left),
            Err(e) => return Err(e),
        };
        let start = op.span.stop;
        let right = cut(operand(src, state, start, remaining, level), start)?;
        let span = Span {
            start: left.span.start,
            stop: right.span.stop,
        };
        left = state.node(
            span,
            NodeKind::BinaryExpression {
                lhs: left.id,
                op: op.id,
                rhs: right.id,
            },
        )?;
    }
}

pub fn parse_shift(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    chain(src, state, pos, depth, Level::Shift)
}

pub fn parse_multiplicative(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    chain(src, state, pos, depth, Level::Multiplicative)
}
