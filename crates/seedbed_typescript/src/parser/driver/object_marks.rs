use crate::error::ParseError;
use crate::parser::full::Parser;
use crate::parser::reader::{Input, scan};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

pub(super) struct Marks {
    pub(super) question: Option<Span>,
    pub(super) bang: Option<Span>,
    pub(super) pos: usize,
}

pub(super) fn marker(
    src: Input<'_, '_>,
    state: &mut Parser,
    pos: usize,
    kind: TokenKind,
    enabled: bool,
) -> Result<(Option<Span>, usize), ParseError> {
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if enabled && item.kind == kind {
        let span = item.span;
        state.log.push(item)?;
        Ok((Some(span), span.stop))
    } else {
        Ok((None, pos))
    }
}

pub(super) fn read(
    src: Input<'_, '_>,
    state: &mut Parser,
    pos: usize,
    enabled: bool,
) -> Result<Marks, ParseError> {
    let (question, q) = marker(src, state, pos, TokenKind::Question, true)?;
    let (bang, stop) = marker(src, state, q, TokenKind::Bang, enabled)?;
    Ok(Marks {
        question,
        bang,
        pos: stop,
    })
}
