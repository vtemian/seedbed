use crate::error::ParseError;
use crate::parser::{Parsed, Parser, Terminal};
use crate::scanner::scan;
use crate::token::{Goal, TokenKind};
use crate::tree::NodeKind;

pub fn property_name(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    goal: Goal,
) -> Result<Parsed, ParseError> {
    let item = match scan(src, pos, goal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if !matches!(
        item.kind,
        TokenKind::Identifier | TokenKind::KwNumber | TokenKind::KwConst | TokenKind::KwIf
    ) {
        return Err(ParseError::Miss);
    }
    let span = item.span;
    state.log.push(item)?;
    state.node(span, NodeKind::Identifier)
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
    let integer = Terminal {
        goal: Goal::Normal,
        kind: TokenKind::Integer,
    };
    match literal(src, state, pos, integer, NodeKind::NumericLiteral) {
        Err(ParseError::Miss) => {}
        result => return result,
    }
    let regex = Terminal {
        goal: Goal::Regex,
        kind: TokenKind::Regex,
    };
    literal(src, state, pos, regex, NodeKind::RegularExpressionLiteral)
}
