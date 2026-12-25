use super::arrow_probe::name;
use crate::error::ParseError;
use crate::parser::full::Request;
use crate::parser::reader::{Input, scan};
use crate::parser::type_word::invalid_escape;
use crate::token::{Goal, Mode, Token, TokenKind};

pub(super) struct Lead {
    pub(super) modifier: Option<Token>,
    pub(super) parameter: Token,
    pub(super) marker: Token,
}

fn peek(src: Input<'_, '_>, mode: Mode, pos: usize) -> Result<Token, ParseError> {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => Ok(t),
        Err(_) => Err(ParseError::Miss),
    }
}

fn names(
    src: Input<'_, '_>,
    mode: Mode,
    q: Request,
    is_async: bool,
) -> Result<(Option<Token>, Token), ParseError> {
    let first = peek(src, mode, q.pos)?;
    if !is_async {
        return Ok((None, first));
    }
    if q.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    if first.kind != TokenKind::KwAsync || invalid_escape(q.context, first.flags) {
        return Err(ParseError::Miss);
    }
    let parameter = peek(src, mode, first.span.stop)?;
    if parameter.preceding_line_break() {
        return Err(ParseError::Miss);
    }
    Ok((Some(first), parameter))
}

pub(super) fn read(
    src: Input<'_, '_>,
    mode: Mode,
    q: Request,
    is_async: bool,
) -> Result<Lead, ParseError> {
    let (modifier, parameter) = names(src, mode, q, is_async)?;
    if q.depth < 2 {
        return Err(ParseError::Exhausted);
    }
    if !name(q.context, parameter.kind) {
        return Err(ParseError::Miss);
    }
    let marker = peek(src, mode, parameter.span.stop)?;
    if marker.kind != TokenKind::Arrow || (is_async && marker.preceding_line_break()) {
        return Err(ParseError::Miss);
    }
    Ok(Lead {
        modifier,
        parameter,
        marker,
    })
}
