use crate::error::ParseError;
use crate::parser::full::{Parser, Request};
use crate::parser::named::property_word;
use crate::parser::reader::{Input, scan};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};

fn allowed(kind: TokenKind) -> bool {
    property_word(kind)
        || kind == TokenKind::StringLiteral
        || kind == TokenKind::Star
        || kind == TokenKind::LeftBrace
}

pub(super) fn read(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
) -> Result<(Span, Token), ParseError> {
    let kw = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if kw.kind != TokenKind::KwImport {
        return Err(ParseError::Miss);
    }
    let span = kw.span;
    if invalid_escape(q.context, kw.flags) {
        return Err(ParseError::SyntaxError { offset: span.start });
    }
    let first = match scan(src, span.stop, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if !allowed(first.kind) {
        return Err(ParseError::Miss);
    }
    state.log.push(kw)?;
    Ok((span, first))
}
