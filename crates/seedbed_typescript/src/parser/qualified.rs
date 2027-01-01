use crate::error::{ParseError, cut};
use crate::parser::full::{Kind, Node, Parsed, Parser, Request};
use crate::parser::named::{property_word, read_property_access};
use crate::parser::reader::{Input, scan};
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};

fn checked_property(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    kind: TokenKind,
) -> Result<Parsed, ParseError> {
    let name = cut(read_property_access(src, state, request), request.pos)?;
    if !request.context.type_probe && kind == TokenKind::PrivateIdentifier {
        return Err(ParseError::SyntaxError {
            offset: name.span.stop,
        });
    }
    Ok(name)
}

fn qualified_property(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    next: &Token,
) -> Result<Parsed, ParseError> {
    if !property_word(next.kind) {
        if request.context.type_probe {
            return state.push(Node {
                span: Span {
                    start: request.pos,
                    stop: request.pos,
                },
                context: request.context,
                kind: Kind::Identifier,
            });
        }
        if next.kind != TokenKind::Eof {
            return Err(ParseError::SyntaxError {
                offset: next.span.start,
            });
        }
    }
    checked_property(src, state, request, next.kind)
}

pub fn parse_qualified_name(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_qualified_name(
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

pub(super) fn read_qualified_name(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let dot = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if dot.kind != TokenKind::Dot {
        return Err(ParseError::Miss);
    }
    let next = match scan(src, dot.span.stop, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if next.kind == TokenKind::Less {
        return Err(ParseError::Miss);
    }
    let inner = Request {
        pos: dot.span.stop,
        depth: request.depth - 1,
        ..request
    };
    state.log.push(dot)?;
    qualified_property(src, state, inner, &next)
}

#[cfg(test)]
mod tests {
    use super::parse_qualified_name;
    use crate::full::{Context, Kind, Parser, Request};
    use crate::{LexError, Mode, ParseError, TokenKind};

    fn request(depth: usize, type_probe: bool) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                type_probe,
                ..Context::root()
            },
        }
    }

    #[test]
    fn only_a_single_less_leaves_the_dot_for_type_arguments() {
        let mut state = Parser::empty(Mode::Tsx);
        for probe in [false, true] {
            for src in ["A", "...", ".5", ". /*x*/ <T>"] {
                assert!(matches!(
                    parse_qualified_name(src.as_bytes(), &mut state, request(1, probe)),
                    Err(ParseError::Miss)
                ));
            }
        }
        assert_eq!(state.log.checkpoint(), 0);
        assert!(matches!(
            parse_qualified_name(b".<<", &mut state, request(1, false)),
            Err(ParseError::SyntaxError { offset: 1 })
        ));
        let Ok(name) = parse_qualified_name(b"   . /*x*/ class", &mut state, request(3, false))
        else {
            panic!("expected a property name")
        };
        assert_eq!((name.span.start, name.span.stop), (11, 16));
        assert!(matches!(
            state.node(name.id).unwrap().kind,
            Kind::Identifier
        ));
        assert!(matches!(state.log.token(1).unwrap().kind, TokenKind::Dot));
        assert!(matches!(
            state.log.token(2).unwrap().kind,
            TokenKind::KwClass
        ));
    }

    #[test]
    fn missing_names_are_synthesized_only_during_lookahead() {
        let mut state = Parser::empty(Mode::Ts);
        for src in [".  ", ".  1", ". /*π*/ ]"] {
            let at = state.log.checkpoint();
            let Ok(key) = parse_qualified_name(src.as_bytes(), &mut state, request(1, true)) else {
                panic!("expected a missing identifier")
            };
            assert_eq!((key.span.start, key.span.stop), (1, 1));
            let node = state.node(key.id).unwrap();
            assert!(node.context.type_probe && matches!(node.kind, Kind::Identifier));
            assert_eq!(state.log.checkpoint(), at + 1);
        }
        assert!(matches!(
            parse_qualified_name(b".  1", &mut state, request(1, false)),
            Err(ParseError::SyntaxError { offset: 3 })
        ));
        assert!(matches!(
            parse_qualified_name(b".  ", &mut state, request(2, false)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_qualified_name(b".  ", &mut state, request(3, false)),
            Err(ParseError::SyntaxError { offset: 1 })
        ));
    }

    #[test]
    fn validation_follows_the_property_access_decision() {
        let mut state = Parser::empty(Mode::Ts);
        let q = request(3, false);
        assert!(matches!(
            parse_qualified_name(b".  #x", &mut state, q),
            Err(ParseError::SyntaxError { offset: 5 })
        ));
        let Ok(key) = parse_qualified_name(b".  #x", &mut state, request(3, true)) else {
            panic!("expected a private name in a type probe")
        };
        assert!(matches!(
            state.node(key.id).unwrap().kind,
            Kind::PrivateIdentifier
        ));
        assert!(matches!(
            parse_qualified_name(b".\n#x next", &mut state, q),
            Err(ParseError::SyntaxError { offset: 1 })
        ));
        assert!(matches!(
            parse_qualified_name(b". /*", &mut state, request(1, true)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 4
            }))
        ));
        assert!(matches!(
            parse_qualified_name(b"/*", &mut state, request(0, false)),
            Err(ParseError::Exhausted)
        ));
    }

    #[test]
    fn logical_qualified_lookahead_distinguishes_dot_and_missing_name() {
        let mut state = Parser::empty(Mode::Tsx);
        let q = Request {
            pos: 1,
            ..request(1, true)
        };
        let input = super::Input {
            src: b"x.\n* <T>",
            entry: Some(0),
            ahead: None,
            javascript: None,
        };
        assert!(matches!(
            super::read_qualified_name(input, &mut state, q),
            Err(ParseError::Miss)
        ));
        assert_eq!(state.log.checkpoint(), 0);
        let hole = super::Input {
            src: b"x.\n* ]",
            ..input
        };
        let Ok(name) = super::read_qualified_name(hole, &mut state, q) else {
            panic!("expected name")
        };
        assert_eq!((name.span.start, name.span.stop), (2, 2));
        assert_eq!(state.log.checkpoint(), 1);
        let private = super::Input {
            src: b"x.\n* #p",
            ..input
        };
        let strict = Request {
            pos: 1,
            ..request(3, false)
        };
        assert!(matches!(
            super::read_qualified_name(private, &mut state, strict),
            Err(ParseError::SyntaxError { offset: 7 })
        ));
    }
}
