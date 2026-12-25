use crate::error::ParseError;
use crate::parser::full::{Context, Parser};
use crate::parser::reader::{Input, scan};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, TokenFlags, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Mode {
    Token,
    Required,
    Word(Context),
    RequiredWord(Context),
}

fn escaped(mode: Mode, flags: TokenFlags) -> bool {
    match mode {
        Mode::Word(context) | Mode::RequiredWord(context) => invalid_escape(context, flags),
        Mode::Token | Mode::Required => false,
    }
}

pub(super) fn take(
    src: Input<'_, '_>,
    state: &mut Parser,
    pos: usize,
    kind: TokenKind,
    mode: Mode,
) -> Result<Span, ParseError> {
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    let span = item.span;
    if item.kind != kind {
        return match mode {
            Mode::Required | Mode::RequiredWord(_) => {
                Err(ParseError::SyntaxError { offset: span.start })
            }
            Mode::Token | Mode::Word(_) => Err(ParseError::Miss),
        };
    }
    if escaped(mode, item.flags) {
        return Err(ParseError::SyntaxError { offset: span.start });
    }
    state.log.push(item)?;
    Ok(span)
}
