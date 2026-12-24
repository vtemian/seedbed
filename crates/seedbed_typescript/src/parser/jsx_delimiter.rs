use crate::error::ParseError;
use crate::parser::full::{JsxEntry, Kind, Node, Parsed, Parser, Request};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};

pub(super) fn entry_goal(entry: JsxEntry) -> Goal {
    match entry {
        JsxEntry::Expression | JsxEntry::Unary => Goal::Normal,
        JsxEntry::Attribute => Goal::JsxAttribute,
        JsxEntry::Child | JsxEntry::Parent(_) => Goal::JsxChild,
    }
}

fn delimiter(
    src: &[u8],
    state: &mut Parser,
    request: Request,
    closing: bool,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    if matches!(state.mode, Mode::Ts) {
        return Err(ParseError::Miss);
    }
    let goal = if closing {
        Goal::JsxChild
    } else {
        entry_goal(request.context.jsx_entry)
    };
    let left = match scan(src, request.pos, goal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    let expected = if closing {
        TokenKind::LessSlash
    } else {
        TokenKind::Less
    };
    if left.kind != expected {
        return Err(ParseError::Miss);
    }
    let right = match scan(src, left.span.stop, Goal::JsxTag, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if right.kind != TokenKind::Greater {
        if closing {
            return Err(ParseError::SyntaxError {
                offset: right.span.start,
            });
        }
        return Err(ParseError::Miss);
    }
    let span = Span {
        start: left.span.start,
        stop: right.span.stop,
    };
    state.log.push(left)?;
    state.log.push(right)?;
    let kind = if closing {
        Kind::JsxClosingFragment
    } else {
        Kind::JsxOpeningFragment
    };
    state.push(Node {
        span,
        context: request.context,
        kind,
    })
}

pub fn parse_jsx_opening_fragment(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    delimiter(src, state, request, false)
}

pub fn parse_jsx_closing_fragment(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    delimiter(src, state, request, true)
}

#[cfg(test)]
mod tests {
    use super::{parse_jsx_closing_fragment, parse_jsx_opening_fragment};
    use crate::full::{Context, JsxEntry, Kind, Parser, Request};
    use crate::{Goal, LexError, Mode, ParseError, TokenKind};

    fn request(entry: JsxEntry) -> Request {
        Request {
            pos: 0,
            depth: 1,
            context: Context {
                jsx_entry: entry,
                ..Context::root()
            },
        }
    }

    #[test]
    fn opening_angle_uses_the_entry_goal_and_excludes_leading_trivia() {
        for entry in [
            JsxEntry::Expression,
            JsxEntry::Unary,
            JsxEntry::Attribute,
            JsxEntry::Child,
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let mut q = request(entry);
            let src = b" < /*x*/ >==";
            if matches!(entry, JsxEntry::Child) {
                assert!(matches!(
                    parse_jsx_opening_fragment(src, &mut state, q),
                    Err(ParseError::Miss)
                ));
                q.pos = 1;
            }
            let Ok(opening) = parse_jsx_opening_fragment(src, &mut state, q) else {
                panic!("expected opening fragment")
            };
            assert_eq!((opening.span.start, opening.span.stop), (1, 10));
            let node = state.node(opening.id).unwrap();
            assert!(matches!(node.kind, Kind::JsxOpeningFragment));
            assert_eq!(state.log.checkpoint(), 2);
            let left = state.log.token(0).unwrap();
            assert!(matches!(left.kind, TokenKind::Less));
            match entry {
                JsxEntry::Expression | JsxEntry::Unary => {
                    assert!(matches!(left.goal, Goal::Normal));
                }
                JsxEntry::Attribute => assert!(matches!(left.goal, Goal::JsxAttribute)),
                JsxEntry::Child | JsxEntry::Parent(_) => {
                    assert!(matches!(left.goal, Goal::JsxChild));
                }
            }
            let right = state.log.token(1).unwrap();
            assert!(matches!(right.kind, TokenKind::Greater));
            assert!(matches!(right.goal, Goal::JsxTag));
        }
    }

    #[test]
    fn closing_angle_uses_child_then_tag_and_requires_the_second_token() {
        let q = request(JsxEntry::Attribute);
        let mut state = Parser::empty(Mode::Tsx);
        let Ok(closing) = parse_jsx_closing_fragment(b"</\n>==", &mut state, q) else {
            panic!("expected closing fragment")
        };
        assert_eq!((closing.span.start, closing.span.stop), (0, 4));
        let node = state.node(closing.id).unwrap();
        assert!(matches!(node.kind, Kind::JsxClosingFragment));
        assert!(matches!(node.context.jsx_entry, JsxEntry::Attribute));
        let left = state.log.token(0).unwrap();
        assert!(matches!(left.kind, TokenKind::LessSlash));
        assert!(matches!(left.goal, Goal::JsxChild));
        let right = state.log.token(1).unwrap();
        assert!(right.preceding_line_break());
        assert!(matches!(right.goal, Goal::JsxTag));
        assert!(matches!(
            parse_jsx_opening_fragment(b"<A>", &mut state, q),
            Err(ParseError::Miss)
        ));
        assert!(matches!(
            parse_jsx_closing_fragment(b" </>", &mut state, q),
            Err(ParseError::Miss)
        ));
        assert!(matches!(
            parse_jsx_closing_fragment(b"</ /*x*/ A>", &mut state, q),
            Err(ParseError::SyntaxError { offset: 9 })
        ));
        assert!(matches!(
            parse_jsx_closing_fragment(b"</", &mut state, q),
            Err(ParseError::SyntaxError { offset: 2 })
        ));
        assert_eq!(state.log.checkpoint(), 2);
    }

    #[test]
    fn depth_and_mode_precede_scanning_and_lexical_errors_are_preserved() {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request(JsxEntry::Expression);
        q.depth = 0;
        assert!(matches!(
            parse_jsx_opening_fragment(b"/*", &mut state, q),
            Err(ParseError::Exhausted)
        ));
        q.depth = 1;
        assert!(matches!(
            parse_jsx_opening_fragment(b"/*", &mut state, q),
            Err(ParseError::Miss)
        ));
        assert!(matches!(
            parse_jsx_closing_fragment(b"</>", &mut state, q),
            Err(ParseError::Miss)
        ));
        let mut state = Parser::empty(Mode::Tsx);
        assert!(matches!(
            parse_jsx_opening_fragment(b"/*", &mut state, q),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 2
            }))
        ));
        assert!(matches!(
            parse_jsx_closing_fragment(b"</ /*", &mut state, q),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 5
            }))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }
}
