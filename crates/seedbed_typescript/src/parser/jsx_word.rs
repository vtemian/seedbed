use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};

pub(super) fn jsx_identifier(
    src: Input<'_, '_>,
    pos: usize,
    mode: Mode,
    required: bool,
) -> Result<Token, ParseError> {
    let item = match scan(src, pos, Goal::JsxTag, mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if !NameRole::Property.accepts(item.kind) {
        if required {
            return Err(ParseError::SyntaxError {
                offset: item.span.start,
            });
        }
        return Err(ParseError::Miss);
    }
    if item.flags.fixed || item.flags.braced {
        return Err(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    Ok(item)
}

fn namespace_pair(
    state: &mut Parser,
    context: Context,
    first: Token,
    colon: Token,
    last: Token,
) -> Result<Parsed, ParseError> {
    let namespace = record(state, context, first, Kind::Identifier)?;
    state.log.push(colon)?;
    let name = record(state, context, last, Kind::Identifier)?;
    state.push(Node {
        span: Span {
            start: namespace.span.start,
            stop: name.span.stop,
        },
        context,
        kind: Kind::JsxNamespacedName {
            namespace: namespace.id,
            name: name.id,
        },
    })
}

pub(super) fn read_jsx_namespaced_name(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    if matches!(state.mode, Mode::Ts) {
        return Err(ParseError::Miss);
    }
    let first = jsx_identifier(src, request.pos, state.mode, false)?;
    let colon = match scan(src, first.span.stop, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if colon.kind == TokenKind::Colon {
        let last = jsx_identifier(src, colon.span.stop, state.mode, true)?;
        namespace_pair(state, request.context, first, colon, last)
    } else {
        Err(ParseError::Miss)
    }
}

fn attribute_identifier(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    let item = jsx_identifier(src, request.pos, state.mode, false)?;
    record(state, request.context, item, Kind::Identifier)
}

pub(super) fn read_jsx_attribute_name(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    if matches!(state.mode, Mode::Ts) {
        return Err(ParseError::Miss);
    }
    let inner = Request {
        depth: request.depth - 1,
        ..request
    };
    match read_jsx_namespaced_name(src, state, inner) {
        Err(ParseError::Miss) => attribute_identifier(src, state, request),
        result => result,
    }
}

pub fn parse_jsx_namespaced_name(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_jsx_namespaced_name(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        request,
    )
}

pub fn parse_jsx_attribute_name(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_jsx_attribute_name(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        request,
    )
}

#[cfg(test)]
mod tests {
    use super::{parse_jsx_attribute_name, parse_jsx_namespaced_name};
    use crate::full::{Context, Kind, Parser, Request};
    use crate::{Goal, LexError, Mode, ParseError};

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn namespaced_words_share_a_normal_colon() {
        let mut state = Parser::empty(Mode::Tsx);
        let Ok(pair) = parse_jsx_attribute_name(b" this : my-tag=", &mut state, request(2)) else {
            panic!("expected a namespaced name")
        };
        assert_eq!((pair.span.start, pair.span.stop), (1, 14));
        let Kind::JsxNamespacedName { namespace, name } = state.node(pair.id).unwrap().kind else {
            panic!("expected namespace and local name")
        };
        let first = state.node(namespace).unwrap();
        let last = state.node(name).unwrap();
        assert!(matches!(first.kind, Kind::Identifier));
        assert!(matches!(last.kind, Kind::Identifier));
        assert_eq!((first.span.start, first.span.stop), (1, 5));
        assert_eq!((last.span.start, last.span.stop), (8, 14));
        assert_eq!(state.log.checkpoint(), 3);
        assert!(matches!(state.log.token(0).unwrap().goal, Goal::JsxTag));
        assert!(matches!(state.log.token(1).unwrap().goal, Goal::Normal));
        assert!(matches!(state.log.token(2).unwrap().goal, Goal::JsxTag));
    }

    #[test]
    fn only_a_missing_colon_allows_a_simple_name() {
        let mut state = Parser::empty(Mode::Tsx);
        for src in ["this", "data-id", "#if-x"] {
            let at = state.log.checkpoint();
            assert!(matches!(
                parse_jsx_namespaced_name(src.as_bytes(), &mut state, request(1)),
                Err(ParseError::Miss)
            ));
            assert_eq!(state.log.checkpoint(), at);
            let Ok(key) = parse_jsx_attribute_name(src.as_bytes(), &mut state, request(2)) else {
                panic!("expected a simple name")
            };
            assert!(matches!(state.node(key.id).unwrap().kind, Kind::Identifier));
            assert_eq!(key.span.stop, src.len());
            assert_eq!(state.log.checkpoint(), at + 1);
        }
        for src in ["a: ", "a: =", r"a: \u0062", r"a: \u{62}"] {
            assert!(matches!(
                parse_jsx_attribute_name(src.as_bytes(), &mut state, request(2)),
                Err(ParseError::SyntaxError { offset: 3 })
            ));
        }
        assert!(matches!(
            parse_jsx_attribute_name(b"a/*", &mut state, request(2)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 3
            }))
        ));
        assert_eq!(state.log.checkpoint(), 3);
    }

    #[test]
    fn jsx_mode_is_checked_before_scanning_or_descending() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_jsx_namespaced_name(b"/*", &mut state, request(0)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_jsx_attribute_name(b"/*", &mut state, request(1)),
            Err(ParseError::Miss)
        ));
        let mut tsx = Parser::empty(Mode::Tsx);
        assert!(matches!(
            parse_jsx_attribute_name(b"this", &mut tsx, request(1)),
            Err(ParseError::Exhausted)
        ));
        let mut q = request(1);
        q.context.type_probe = true;
        assert!(matches!(
            parse_jsx_namespaced_name(br" \u0061:b", &mut tsx, q),
            Err(ParseError::SyntaxError { offset: 1 })
        ));
    }

    #[test]
    fn logical_namespaced_words_keep_the_colon_goal_and_reject_escapes() {
        let src = super::Input {
            src: b"T\n* ns\n* :\n* id=",
            entry: Some(0),
            ahead: None,
            javascript: None,
        };
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(2);
        q.pos = 1;
        let Ok(pair) = super::read_jsx_attribute_name(src, &mut state, q) else {
            panic!("expected logical JSX tokens")
        };
        assert_eq!((pair.span.start, pair.span.stop), (4, 15));
        assert_eq!(state.log.checkpoint(), 3);
        assert!(matches!(state.log.token(0).unwrap().goal, Goal::JsxTag));
        assert!(matches!(state.log.token(1).unwrap().goal, Goal::Normal));
        assert!(matches!(state.log.token(2).unwrap().goal, Goal::JsxTag));
        let bad = super::Input {
            src: b"Tns:\n* \\u0061",
            entry: Some(0),
            ahead: None,
            javascript: None,
        };
        assert!(matches!(
            super::read_jsx_attribute_name(bad, &mut state, q),
            Err(ParseError::SyntaxError { offset: 7 })
        ));
        assert_eq!(state.log.checkpoint(), 3);
    }
}
