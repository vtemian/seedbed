use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::{Parsed, Parser, Terminal};
use crate::scanner::scan;
use crate::token::{Goal, TokenFlags, TokenKind};
use crate::tree::NodeKind;

fn jsx_escape(goal: Goal, flags: TokenFlags) -> bool {
    matches!(goal, Goal::JsxTag) && (flags.fixed || flags.braced)
}

fn property_kind(tag: bool, kind: TokenKind) -> NodeKind {
    if tag && kind == TokenKind::KwThis {
        NodeKind::ThisKeyword
    } else {
        NodeKind::Identifier
    }
}

pub(super) fn property_word(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    goal: Goal,
    tag: bool,
) -> Result<Parsed, ParseError> {
    let item = match scan(src, pos, goal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if !NameRole::Property.accepts(item.kind) {
        return Err(ParseError::Miss);
    }
    let span = item.span;
    if jsx_escape(goal, item.flags) {
        return Err(ParseError::SyntaxError { offset: span.start });
    }
    let kind = property_kind(tag, item.kind);
    state.log.push(item)?;
    state.node(span, kind)
}

pub fn property_name(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    goal: Goal,
) -> Result<Parsed, ParseError> {
    property_word(src, state, pos, goal, false)
}

fn literal(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    want: Terminal,
    kind: NodeKind,
) -> Result<Parsed, ParseError> {
    let span = state.take(src, pos, want.goal, want.kind)?;
    state.node(span, kind)
}

pub fn primary_atom(src: &[u8], state: &mut Parser, pos: usize) -> Result<Parsed, ParseError> {
    match state.ident(src, pos) {
        Err(ParseError::Miss) => {}
        result => return result,
    }
    let number = Terminal {
        goal: Goal::Normal,
        kind: TokenKind::NumericLiteral,
    };
    match literal(src, state, pos, number, NodeKind::NumericLiteral) {
        Err(ParseError::Miss) => {}
        result => return result,
    }
    let bigint = Terminal {
        goal: Goal::Normal,
        kind: TokenKind::BigIntLiteral,
    };
    match literal(src, state, pos, bigint, NodeKind::BigIntLiteral) {
        Err(ParseError::Miss) => {}
        result => return result,
    }
    let string = Terminal {
        goal: Goal::Normal,
        kind: TokenKind::StringLiteral,
    };
    match literal(src, state, pos, string, NodeKind::StringLiteral) {
        Err(ParseError::Miss) => {}
        result => return result,
    }
    let regex = Terminal {
        goal: Goal::Regex,
        kind: TokenKind::Regex,
    };
    literal(src, state, pos, regex, NodeKind::RegularExpressionLiteral)
}
