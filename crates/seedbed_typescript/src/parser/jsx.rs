use alloc::vec::Vec;

use crate::error::ParseError;
use crate::parser::atom::{property_name, property_word};
use crate::parser::expression::parse_expression;
use crate::parser::head::optional_arguments;
use crate::parser::{Parsed, Parser};
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};
use crate::tree::{Items, NodeKind};

fn jsx_attribute_body(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    let name = property_name(src, state, pos, Goal::JsxTag)?;
    let equal = state.take(src, name.span.stop, Goal::JsxTag, TokenKind::Equal)?;
    let left = state.take(src, equal.stop, Goal::JsxTag, TokenKind::LeftBrace)?;
    let expression = parse_expression(src, state, left.stop, depth)?;
    let right = state.take(
        src,
        expression.span.stop,
        Goal::Normal,
        TokenKind::RightBrace,
    )?;
    let value = state.node(
        Span {
            start: left.start,
            stop: right.stop,
        },
        NodeKind::JsxExpression {
            value: expression.id,
        },
    )?;
    state.node(
        Span {
            start: name.span.start,
            stop: right.stop,
        },
        NodeKind::JsxAttribute {
            name: name.id,
            value: value.id,
        },
    )
}

pub fn parse_jsx_attribute(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    if matches!(state.mode, Mode::Ts) {
        return Err(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    let result = jsx_attribute_body(src, state, pos, depth - 1);
    state.finish(saved, result)
}

fn jsx_attributes(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    let mut values = Vec::new();
    let mut start = pos;
    let mut stop = pos;
    loop {
        let attr = match parse_jsx_attribute(src, state, stop, depth) {
            Ok(attr) => attr,
            Err(ParseError::Miss) => break,
            Err(e) => return Err(e),
        };
        if values.is_empty() {
            start = attr.span.start;
        }
        values.push(attr.id);
        stop = attr.span.stop;
    }
    let properties = Items {
        span: Span { start: pos, stop },
        values,
        trailing_comma: false,
    };
    state.node(Span { start, stop }, NodeKind::JsxAttributes { properties })
}

fn jsx_self_closing_element_body(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    let left = state.take(src, pos, Goal::JsxTag, TokenKind::Less)?;
    let name = property_word(src, state, left.stop, Goal::JsxTag, true)?;
    let (stop, types) = optional_arguments(src, state, name.span.stop, depth)?;
    let attrs = jsx_attributes(src, state, stop, depth)?;
    let slash = state.take(src, attrs.span.stop, Goal::JsxTag, TokenKind::Slash)?;
    let right = state.take(src, slash.stop, Goal::JsxTag, TokenKind::Greater)?;
    state.node(
        Span {
            start: left.start,
            stop: right.stop,
        },
        NodeKind::JsxSelfClosingElement {
            tag_name: name.id,
            types,
            attrs: attrs.id,
        },
    )
}

pub fn parse_jsx_self_closing_element(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    if matches!(state.mode, Mode::Ts) {
        return Err(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    let result = jsx_self_closing_element_body(src, state, pos, depth - 1);
    state.finish(saved, result)
}
