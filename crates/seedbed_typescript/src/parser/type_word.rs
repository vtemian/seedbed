use crate::error::ParseError;
use crate::parser::full::{Context, Kind, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::scanner::scan;
use crate::token::{Goal, TokenFlags, TokenKind};

pub(super) fn invalid_escape(context: Context, flags: TokenFlags) -> bool {
    !context.type_probe && (flags.fixed || flags.braced)
}

pub fn parse_this_type(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let item = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::KwThis {
        if invalid_escape(request.context, item.flags) {
            return Err(ParseError::SyntaxError {
                offset: item.span.start,
            });
        }
        record(state, request.context, item, Kind::ThisType)
    } else {
        Err(ParseError::Miss)
    }
}

pub fn parse_async_arrow_head(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let item = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::KwAsync {
        if invalid_escape(request.context, item.flags) {
            return Err(ParseError::SyntaxError {
                offset: item.span.start,
            });
        }
        let next = match scan(src, item.span.stop, Goal::Normal, state.mode) {
            Ok(next) => next,
            Err(e) => return Err(ParseError::Lexical(e)),
        };
        if !next.preceding_line_break() {
            return record(state, request.context, item, Kind::AsyncKeyword);
        }
    }
    Err(ParseError::Miss)
}

pub(super) fn primitive_kind(k: TokenKind) -> bool {
    matches!(
        k,
        TokenKind::KwAny
            | TokenKind::KwUnknown
            | TokenKind::KwString
            | TokenKind::KwNumber
            | TokenKind::KwBigint
            | TokenKind::KwSymbol
            | TokenKind::KwBoolean
            | TokenKind::KwUndefined
            | TokenKind::KwNever
            | TokenKind::KwObject
            | TokenKind::KwVoid
    )
}

pub fn parse_keyword_type(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let item = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    let k = item.kind;
    if !primitive_kind(k) {
        return Err(ParseError::Miss);
    }
    if k != TokenKind::KwVoid {
        let next = match scan(src, item.span.stop, Goal::Normal, state.mode) {
            Ok(next) => next,
            Err(e) => return Err(ParseError::Lexical(e)),
        };
        if next.kind == TokenKind::Dot {
            return Err(ParseError::Miss);
        }
    }
    if invalid_escape(request.context, item.flags) {
        return Err(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    record(state, request.context, item, Kind::KeywordType(k))
}

#[cfg(test)]
mod tests {
    use super::{parse_async_arrow_head, parse_keyword_type, parse_this_type};
    use crate::full::{Context, Kind, Parser, Request};
    use crate::{Goal, LexError, Mode, ParseError, TokenKind};

    fn request(type_probe: bool) -> Request {
        Request {
            pos: 0,
            depth: 1,
            context: Context {
                type_probe,
                ..Context::root()
            },
        }
    }

    #[test]
    fn this_type_checks_escapes_without_looking_past_the_word() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"  th\\u{69}s/*";
        let mut q = request(false);
        q.depth = 0;
        assert!(matches!(
            parse_this_type(b"/*", &mut state, q),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_this_type(src, &mut state, request(false)),
            Err(ParseError::SyntaxError { offset: 2 })
        ));
        let Ok(parsed) = parse_this_type(src, &mut state, request(true)) else {
            panic!("expected this in a type probe")
        };
        let node = state.node(parsed.id).unwrap();
        assert!(matches!(node.kind, Kind::ThisType));
        assert!(node.context.type_probe);
        assert_eq!(parsed.span.stop, src.len() - 2);
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn async_checks_escapes_before_peeking_across_trivia() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b" as\\u0079nc/*";
        assert!(matches!(
            parse_async_arrow_head(src, &mut state, request(false)),
            Err(ParseError::SyntaxError { offset: 1 })
        ));
        assert!(matches!(
            parse_async_arrow_head(src, &mut state, request(true)),
            Err(ParseError::Lexical(LexError::UnterminatedComment { offset })) if offset == src.len()
        ));
        for src in [b"async\n".as_slice(), b"async/*\n*/x", b"other/*"] {
            assert!(matches!(
                parse_async_arrow_head(src, &mut state, request(false)),
                Err(ParseError::Miss)
            ));
        }
        let Ok(head) = parse_async_arrow_head(b"async /**/ x", &mut state, request(false)) else {
            panic!("expected a same-line async head")
        };
        assert!(matches!(
            state.node(head.id).unwrap().kind,
            Kind::AsyncKeyword
        ));
        assert_eq!(head.span.stop, 5);
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn dotted_keywords_decline_before_escape_validation() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"n\\u0075mber/*";
        assert!(matches!(
            parse_keyword_type(src, &mut state, request(false)),
            Err(ParseError::Lexical(LexError::UnterminatedComment { offset })) if offset == src.len()
        ));
        for probe in [false, true] {
            assert!(matches!(
                parse_keyword_type(b"n\\u0075mber\n.X", &mut state, request(probe)),
                Err(ParseError::Miss)
            ));
        }
        assert!(matches!(
            parse_keyword_type(b" n\\u0075mber", &mut state, request(false)),
            Err(ParseError::SyntaxError { offset: 1 })
        ));
        assert!(parse_keyword_type(b"n\\u0075mber", &mut state, request(true)).is_ok());
        assert!(parse_keyword_type(b"void/*", &mut state, request(false)).is_ok());
        assert_eq!(state.log.checkpoint(), 2);
    }

    #[test]
    fn primitive_nodes_retain_their_exact_keyword() {
        let mut state = Parser::empty(Mode::Tsx);
        assert!(matches!(
            parse_keyword_type(b"this/*", &mut state, request(false)),
            Err(ParseError::Miss)
        ));
        for (src, kind) in [
            (b"any".as_slice(), TokenKind::KwAny),
            (b"unknown", TokenKind::KwUnknown),
            (b"string", TokenKind::KwString),
            (b"number", TokenKind::KwNumber),
            (b"bigint", TokenKind::KwBigint),
            (b"symbol", TokenKind::KwSymbol),
            (b"boolean", TokenKind::KwBoolean),
            (b"undefined", TokenKind::KwUndefined),
            (b"never", TokenKind::KwNever),
            (b"object", TokenKind::KwObject),
            (b"void", TokenKind::KwVoid),
        ] {
            let at = state.log.checkpoint();
            let Ok(parsed) = parse_keyword_type(src, &mut state, request(false)) else {
                panic!("expected a primitive keyword")
            };
            assert!(
                matches!(state.node(parsed.id).unwrap().kind, Kind::KeywordType(k) if k == kind)
            );
            assert_eq!(parsed.span.stop, src.len());
            assert!(matches!(state.log.token(at).unwrap().goal, Goal::Normal));
            assert_eq!(state.log.checkpoint(), at + 1);
        }
        assert_eq!(state.log.checkpoint(), 11);
    }
}
