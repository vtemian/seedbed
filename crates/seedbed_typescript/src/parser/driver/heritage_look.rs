use super::{constructor, yield_expression};
use crate::error::ParseError;
use crate::parser::full::{Context, Request};
use crate::parser::reader::{Input, scan};
use crate::token::{Goal, Mode, TokenKind};

fn ordinary(ctx: Context, k: TokenKind) -> bool {
    !matches!(
        k,
        TokenKind::Eof
            | TokenKind::LeftBrace
            | TokenKind::KwImplements
            | TokenKind::PrivateIdentifier
            | TokenKind::At
    ) && (k == TokenKind::KwImport || constructor::lead(ctx, k))
}

fn object(src: Input<'_, '_>, mode: Mode, pos: usize) -> bool {
    let Ok(right) = scan(src, pos, Goal::Normal, mode) else {
        return true;
    };
    if right.kind != TokenKind::RightBrace {
        return true;
    }
    let Ok(after) = scan(src, right.span.stop, Goal::Normal, mode) else {
        return true;
    };
    matches!(
        after.kind,
        TokenKind::Comma | TokenKind::LeftBrace | TokenKind::KwExtends | TokenKind::KwImplements
    )
}

fn name(src: Input<'_, '_>, mode: Mode, allow_in: bool, pos: usize) -> bool {
    let Ok(t) = scan(src, pos, Goal::Normal, mode) else {
        return true;
    };
    !yield_expression::expression_start(src, mode, allow_in, &t)
}

pub(super) fn ahead(src: Input<'_, '_>, mode: Mode, q: Request) -> Result<bool, ParseError> {
    let t = match scan(src, q.pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if ordinary(q.context, t.kind) {
        return Ok(true);
    }
    if t.kind == TokenKind::LeftBrace {
        return Ok(object(src, mode, t.span.stop));
    }
    if t.kind == TokenKind::KwImplements {
        return Ok(name(src, mode, q.context.allow_in, t.span.stop));
    }
    Ok(false)
}
