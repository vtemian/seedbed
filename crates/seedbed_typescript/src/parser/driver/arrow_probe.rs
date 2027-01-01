use crate::error::{LexError, ParseError};
use crate::name_role::NameRole;
use crate::parser::full::{Context, Request};
use crate::parser::modifier::modifier_kind;
use crate::parser::primary::permits_reference;
use crate::parser::reader::{Input, scan};
use crate::token::{Goal, Mode, Token, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Decision {
    Declined,
    Possible,
    Definite,
}

pub(super) fn name(context: Context, kind: TokenKind) -> bool {
    NameRole::Ordinary.accepts(kind) && permits_reference(context, kind)
}

fn is_modifier(kind: TokenKind) -> bool {
    kind != TokenKind::KwAsync && modifier_kind(kind)
}

fn following(
    src: Input<'_, '_>,
    mode: Mode,
    pos: usize,
    marker: TokenKind,
) -> Result<(TokenKind, Option<TokenKind>), LexError> {
    let next = scan(src, pos, Goal::Normal, mode)?;
    if next.kind == marker {
        let after = scan(src, next.span.stop, Goal::Normal, mode)?;
        Ok((next.kind, Some(after.kind)))
    } else {
        Ok((next.kind, None))
    }
}

fn after_question(after: Option<TokenKind>) -> bool {
    matches!(
        after,
        Some(TokenKind::Colon | TokenKind::Comma | TokenKind::Equal | TokenKind::RightParen)
    )
}

fn name_tail(next: TokenKind, after: Option<TokenKind>) -> Decision {
    if next == TokenKind::Colon {
        return Decision::Definite;
    }
    if next == TokenKind::Question {
        return if after_question(after) {
            Decision::Definite
        } else {
            Decision::Declined
        };
    }
    if matches!(
        next,
        TokenKind::Comma | TokenKind::Equal | TokenKind::RightParen
    ) {
        Decision::Possible
    } else {
        Decision::Declined
    }
}

fn named(
    context: Context,
    first: TokenKind,
    next: TokenKind,
    after: Option<TokenKind>,
) -> Decision {
    if is_modifier(first) && name(context, next) {
        return if next == TokenKind::KwAs {
            Decision::Declined
        } else {
            Decision::Definite
        };
    }
    if first != TokenKind::KwThis && !name(context, first) {
        return Decision::Declined;
    }
    name_tail(next, after)
}

fn empty(next: TokenKind) -> Decision {
    if matches!(
        next,
        TokenKind::Arrow | TokenKind::Colon | TokenKind::LeftBrace
    ) {
        Decision::Definite
    } else {
        Decision::Declined
    }
}

fn other(first: TokenKind) -> Decision {
    if matches!(first, TokenKind::LeftBrace | TokenKind::LeftBracket) {
        Decision::Possible
    } else if first == TokenKind::Ellipsis {
        Decision::Definite
    } else {
        Decision::Declined
    }
}

fn paren_at(
    src: Input<'_, '_>,
    mode: Mode,
    context: Context,
    pos: usize,
) -> Result<Decision, LexError> {
    let first = scan(src, pos, Goal::Normal, mode)?;
    if first.kind == TokenKind::RightParen {
        let next = scan(src, first.span.stop, Goal::Normal, mode)?;
        return Ok(empty(next.kind));
    }
    if NameRole::Property.accepts(first.kind) {
        let (next, after) = following(src, mode, first.span.stop, TokenKind::Question)?;
        return Ok(named(context, first.kind, next, after));
    }
    Ok(other(first.kind))
}

fn valid_bound(bound: Option<TokenKind>) -> bool {
    match bound {
        Some(kind) => !matches!(
            kind,
            TokenKind::Equal | TokenKind::Greater | TokenKind::Slash
        ),
        None => false,
    }
}

fn type_tail(next: TokenKind, bound: Option<TokenKind>) -> Decision {
    if matches!(next, TokenKind::Comma | TokenKind::Equal)
        || (next == TokenKind::KwExtends && valid_bound(bound))
    {
        Decision::Definite
    } else {
        Decision::Declined
    }
}

fn tsx_after(src: Input<'_, '_>, mode: Mode, pos: usize) -> Result<Decision, LexError> {
    let (next, bound) = following(src, mode, pos, TokenKind::KwExtends)?;
    Ok(type_tail(next, bound))
}

fn generic_at(
    src: Input<'_, '_>,
    mode: Mode,
    context: Context,
    pos: usize,
) -> Result<Decision, LexError> {
    let first = scan(src, pos, Goal::Normal, mode)?;
    if matches!(mode, Mode::Ts) {
        return if first.kind == TokenKind::KwConst || name(context, first.kind) {
            Ok(Decision::Possible)
        } else {
            Ok(Decision::Declined)
        };
    }
    if first.kind == TokenKind::KwConst {
        let word = scan(src, first.span.stop, Goal::Normal, mode)?;
        if NameRole::Property.accepts(word.kind) {
            return tsx_after(src, mode, word.span.stop);
        }
        return Ok(Decision::Declined);
    }
    if name(context, first.kind) {
        return tsx_after(src, mode, first.span.stop);
    }
    Ok(Decision::Declined)
}

fn probe(
    src: Input<'_, '_>,
    mode: Mode,
    context: Context,
    left: &Token,
    generic: bool,
) -> Result<Decision, ParseError> {
    let opener = if generic {
        TokenKind::Less
    } else {
        TokenKind::LeftParen
    };
    if left.kind != opener {
        return Err(ParseError::Miss);
    }
    let result = if generic {
        generic_at(src, mode, context, left.span.stop)
    } else {
        paren_at(src, mode, context, left.span.stop)
    };
    match result {
        Ok(value) => Ok(value),
        Err(e) => Err(ParseError::Lexical(e)),
    }
}

pub(super) fn decide(
    src: Input<'_, '_>,
    mode: Mode,
    request: Request,
    is_async: bool,
    generic: bool,
) -> Result<Decision, ParseError> {
    let first = match scan(src, request.pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if !is_async {
        return probe(src, mode, request.context, &first, generic);
    }
    if first.kind != TokenKind::KwAsync {
        return Err(ParseError::Miss);
    }
    let left = match scan(src, first.span.stop, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if left.preceding_line_break() {
        return Err(ParseError::Miss);
    }
    probe(src, mode, request.context, &left, generic)
}

#[cfg(test)]
pub(super) fn decide_plain(
    src: &[u8],
    mode: Mode,
    request: Request,
    is_async: bool,
    generic: bool,
) -> Result<Decision, ParseError> {
    decide(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        mode,
        request,
        is_async,
        generic,
    )
}

#[cfg(test)]
mod tests {
    use super::{Context, Decision, Mode, ParseError, Request, decide_plain as decide};

    fn request() -> Request {
        Request {
            pos: 0,
            depth: 0,
            context: Context::root(),
        }
    }

    #[test]
    fn parentheses_distinguish_ambiguity_parameters_and_grouping() {
        fn read(s: &str) -> Result<Decision, ParseError> {
            decide(s.as_bytes(), Mode::Ts, request(), false, false)
        }
        for src in ["(x)", "([x])", "({x})", "(x=1)"] {
            assert!(matches!(read(src), Ok(Decision::Possible)));
        }
        for src in ["() =>", "(...xs)", "(x?:T)", "(public x)", "(this: T)"] {
            assert!(matches!(read(src), Ok(Decision::Definite)));
        }
        for src in ["()", "(x ? y : z)", "(public as T)", "(async x)"] {
            assert!(matches!(read(src), Ok(Decision::Declined)));
        }
        assert!(matches!(read("x /*"), Err(ParseError::Miss)));
        assert!(matches!(read("(x?/*"), Err(ParseError::Lexical(_))));
    }

    #[test]
    fn generic_decisions_depend_on_dialect_and_bound() {
        fn read(s: &str, mode: Mode) -> Result<Decision, ParseError> {
            decide(s.as_bytes(), mode, request(), false, true)
        }
        for src in ["<T>", "<const /*"] {
            assert!(matches!(read(src, Mode::Ts), Ok(Decision::Possible)));
        }
        for src in ["<T,>", "<T = U>", "<const T,>", "<T extends {}>"] {
            assert!(matches!(read(src, Mode::Tsx), Ok(Decision::Definite)));
        }
        for src in ["<T>", "<T extends>", "<T extends/>", "<T extends={x}>"] {
            assert!(matches!(read(src, Mode::Tsx), Ok(Decision::Declined)));
        }
        assert!(matches!(
            read("<T extends /*", Mode::Tsx),
            Err(ParseError::Lexical(_))
        ));
    }

    #[test]
    fn async_reuses_the_next_opener_and_keeps_context() {
        fn read(s: &str, generic: bool) -> Result<Decision, ParseError> {
            let mut q = request();
            q.pos = 1;
            q.context.await_context = true;
            q.context.yield_context = true;
            decide(s.as_bytes(), Mode::Tsx, q, true, generic)
        }
        assert!(matches!(read("!async (x)", false), Ok(Decision::Possible)));
        for (src, generic) in [("!async (yield)", false), ("!async <await,>", true)] {
            assert!(matches!(read(src, generic), Ok(Decision::Declined)));
        }
        assert!(matches!(
            read("!async <const await,>", true),
            Ok(Decision::Definite)
        ));
        assert!(matches!(
            read("!async /*\n*/ (x)", false),
            Err(ParseError::Miss)
        ));
        assert!(matches!(read("!async (x)", true), Err(ParseError::Miss)));
        assert!(matches!(
            read("!async /*", true),
            Err(ParseError::Lexical(_))
        ));
    }
}
