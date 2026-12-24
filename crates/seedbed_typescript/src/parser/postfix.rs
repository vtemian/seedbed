use alloc::vec::Vec;

use crate::error::{ParseError, cut};
use crate::parser::atom::{primary_atom, property_name};
use crate::parser::expression::parse_expression;
use crate::parser::head::call_head;
use crate::parser::jsx::parse_jsx_self_closing_element;
use crate::parser::{Parsed, Parser};
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};
use crate::tree::{Items, NodeId, NodeKind};

fn group(src: &[u8], state: &mut Parser, pos: usize, depth: usize) -> Result<Parsed, ParseError> {
    let left = state.take(src, pos, Goal::Normal, TokenKind::LeftParen)?;
    let value = parse_expression(src, state, left.stop, depth)?;
    let right = state.take(src, value.span.stop, Goal::Normal, TokenKind::RightParen)?;
    let span = Span {
        start: left.start,
        stop: right.stop,
    };
    state.node(span, NodeKind::ParenthesizedExpression { value: value.id })
}

pub fn parse_primary_expression(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    match primary_atom(src, state, pos) {
        Err(ParseError::Miss) => {}
        result => return result,
    }
    let saved = state.log.checkpoint();
    let result = group(src, state, pos, depth - 1);
    match state.finish(saved, result) {
        Err(ParseError::Miss) => {}
        other => return other,
    }
    match state.mode {
        Mode::Ts => Err(ParseError::Miss),
        Mode::Tsx => parse_jsx_self_closing_element(src, state, pos, depth - 1),
    }
}

fn property(src: &[u8], state: &mut Parser, base: Parsed) -> Result<Parsed, ParseError> {
    let dot = state.take(src, base.span.stop, Goal::Normal, TokenKind::Dot)?;
    let name = property_name(src, state, dot.stop, Goal::Normal)?;
    let span = Span {
        start: base.span.start,
        stop: name.span.stop,
    };
    state.node(
        span,
        NodeKind::PropertyAccessExpression {
            base: base.id,
            name: name.id,
        },
    )
}

fn call(src: &[u8], state: &mut Parser, base: Parsed, depth: usize) -> Result<Parsed, ParseError> {
    let head = call_head(src, state, base.span.stop, depth)?;
    let start = head.left.stop;
    let mut values = Vec::new();
    let stop = match parse_expression(src, state, start, depth) {
        Ok(value) => {
            values.push(value.id);
            value.span.stop
        }
        Err(ParseError::Miss) => start,
        Err(e) => return Err(e),
    };
    let right = cut(
        state.take(src, stop, Goal::Normal, TokenKind::RightParen),
        stop,
    )?;
    let args = Items {
        span: Span { start, stop },
        values,
        trailing_comma: false,
    };
    let span = Span {
        start: base.span.start,
        stop: right.stop,
    };
    state.node(
        span,
        NodeKind::CallExpression {
            base: base.id,
            types: head.types,
            args,
        },
    )
}

fn suffix(
    src: &[u8],
    state: &mut Parser,
    base: Parsed,
    depth: usize,
) -> Result<Parsed, ParseError> {
    let saved = state.log.checkpoint();
    let result = property(src, state, base);
    match state.finish(saved, result) {
        Err(ParseError::Miss) => call(src, state, base, depth),
        other => other,
    }
}

fn is_jsx(state: &Parser, id: NodeId) -> bool {
    let Some(node) = state.arena.node(id) else {
        return false;
    };
    matches!(node.kind, NodeKind::JsxSelfClosingElement { .. })
}

fn left_hand_side_body(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    let base = parse_primary_expression(src, state, pos, depth)?;
    let mut value = base;
    loop {
        match suffix(src, state, value, depth) {
            Ok(next) => value = next,
            Err(ParseError::Miss) => break,
            Err(e) => return Err(e),
        }
    }
    if value.span.stop != base.span.stop && is_jsx(state, base.id) {
        return Err(ParseError::Miss);
    }
    Ok(value)
}

pub fn parse_left_hand_side(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let saved = state.log.checkpoint();
    let result = left_hand_side_body(src, state, pos, depth - 1);
    state.finish(saved, result)
}
