use super::arrow_probe;
use crate::error::ParseError;
use crate::parser::full::{Context, NodeId, Parser, Request};
use crate::parser::primary::read_identifier_reference;
use crate::parser::reader::{Input, scan};
use crate::parser::type_word::invalid_escape;
use crate::token::{Goal, Token, TokenKind};

#[derive(Clone, Copy)]
pub(super) struct Lead {
    pub(super) q: Request,
    pub(super) saved: usize,
    pub(super) start: usize,
    pub(super) ident: NodeId,
    pub(super) pos: usize,
}

fn issue(context: Context, keyword: TokenKind, next: &Token) -> Option<usize> {
    if keyword == TokenKind::KwType && next.preceding_line_break() {
        return Some(next.span.start);
    }
    if next.kind == TokenKind::Eof || arrow_probe::name(context, next.kind) {
        None
    } else {
        Some(next.span.start)
    }
}

pub(super) fn head(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    keyword: TokenKind,
) -> Result<Lead, ParseError> {
    let kw = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if kw.kind != keyword {
        return Err(ParseError::Miss);
    }
    if invalid_escape(q.context, kw.flags) {
        return Err(ParseError::SyntaxError {
            offset: kw.span.start,
        });
    }
    let pos = kw.span.stop;
    let next = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if keyword == TokenKind::KwModule && next.kind == TokenKind::StringLiteral {
        return Err(ParseError::Miss);
    }
    if let Some(offset) = issue(q.context, keyword, &next) {
        return Err(ParseError::SyntaxError { offset });
    }
    let saved = state.log.checkpoint();
    let start = kw.span.start;
    state.log.push(kw)?;
    match read_identifier_reference(src, state, Request { pos, ..q }) {
        Ok(n) => Ok(Lead {
            q,
            saved,
            start,
            ident: n.id,
            pos: n.span.stop,
        }),
        Err(ParseError::Miss) => Err(ParseError::SyntaxError { offset: pos }),
        Err(e) => Err(e),
    }
}
