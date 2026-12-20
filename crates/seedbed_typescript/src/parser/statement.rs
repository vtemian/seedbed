use crate::error::{ParseError, cut};
use crate::parser::expression::parse_expression;
use crate::parser::variable::parse_variable_statement;
use crate::parser::{Parsed, Parser};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use crate::tree::NodeKind;

fn expression_statement(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    let value = parse_expression(src, state, pos, depth)?;
    let stop = value.span.stop;
    let semi = cut(
        state.take(src, stop, Goal::Normal, TokenKind::Semicolon),
        stop,
    )?;
    state.node(
        Span {
            start: value.span.start,
            stop: semi.stop,
        },
        NodeKind::ExpressionStatement { value: value.id },
    )
}

fn conditional(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    let kw = state.take(src, pos, Goal::Normal, TokenKind::KwIf)?;
    let left = cut(
        state.take(src, kw.stop, Goal::Normal, TokenKind::LeftParen),
        kw.stop,
    )?;
    let condition = cut(parse_expression(src, state, left.stop, depth), left.stop)?;
    let stop = condition.span.stop;
    let right = cut(
        state.take(src, stop, Goal::Normal, TokenKind::RightParen),
        stop,
    )?;
    let yes = cut(parse_statement(src, state, right.stop, depth), right.stop)?;
    state.node(
        Span {
            start: kw.start,
            stop: yes.span.stop,
        },
        NodeKind::IfStatement {
            condition: condition.id,
            yes: yes.id,
            otherwise: None,
        },
    )
}

pub fn parse_statement(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let remaining = depth - 1;
    match parse_variable_statement(src, state, pos, remaining) {
        Err(ParseError::Miss) => match conditional(src, state, pos, remaining) {
            Err(ParseError::Miss) => expression_statement(src, state, pos, remaining),
            result => result,
        },
        result => result,
    }
}
