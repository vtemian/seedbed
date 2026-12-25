use crate::error::ParseError;
use crate::parser::full::Parser;
use crate::parser::reader::{Input, scan};
use crate::token::{Goal, TokenKind};

pub(super) fn required(
    src: Input<'_, '_>,
    state: &mut Parser,
    pos: usize,
    kind: TokenKind,
) -> Result<usize, ParseError> {
    let right = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if right.kind != kind {
        return Err(ParseError::SyntaxError {
            offset: right.span.start,
        });
    }
    let stop = right.span.stop;
    state.log.push(right)?;
    Ok(stop)
}

pub(super) fn read(
    src: Input<'_, '_>,
    state: &mut Parser,
    pos: usize,
    kind: TokenKind,
    probe: bool,
) -> Result<usize, ParseError> {
    if probe {
        let look = match scan(src, pos, Goal::TypeDelimiter, state.mode) {
            Ok(t) => t,
            Err(e) => return Err(ParseError::Lexical(e)),
        };
        if look.kind != kind {
            return Ok(pos);
        }
    }
    required(src, state, pos, kind)
}
