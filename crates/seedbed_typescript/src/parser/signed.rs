use crate::error::ParseError;
use crate::parser::full::{Context, Kind, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::type_word::invalid_escape;
use crate::token::{Goal, Token, TokenKind};

fn signed_tail(
    src: Input<'_, '_>,
    state: &mut Parser,
    context: Context,
    sign: Token,
    form: (Kind, TokenKind),
) -> Result<(Parsed, usize), ParseError> {
    let (kind, required) = form;
    let next = match scan(src, sign.span.stop, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if next.kind != required || invalid_escape(context, next.flags) {
        return Err(ParseError::SyntaxError {
            offset: next.span.start,
        });
    }
    let stop = next.span.stop;
    let parsed = record(state, context, sign, kind)?;
    state.log.push(next)?;
    Ok((parsed, stop))
}

fn modifier(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    readonly: bool,
) -> Result<(Parsed, usize), ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let item = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    let required = if readonly {
        TokenKind::KwReadonly
    } else {
        TokenKind::Question
    };
    let context = request.context;
    if item.kind == required {
        if readonly && invalid_escape(context, item.flags) {
            return Err(ParseError::SyntaxError {
                offset: item.span.start,
            });
        }
        let kind = if readonly {
            Kind::ReadonlyKeyword
        } else {
            Kind::QuestionToken
        };
        let stop = item.span.stop;
        let parsed = record(state, context, item, kind)?;
        Ok((parsed, stop))
    } else if item.kind == TokenKind::Plus {
        signed_tail(src, state, context, item, (Kind::PlusToken, required))
    } else if item.kind == TokenKind::Minus {
        signed_tail(src, state, context, item, (Kind::MinusToken, required))
    } else {
        Err(ParseError::Miss)
    }
}

pub fn parse_optional_modifier(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<(Parsed, usize), ParseError> {
    read_optional_modifier(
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

pub(super) fn read_optional_modifier(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<(Parsed, usize), ParseError> {
    modifier(src, state, request, false)
}

pub fn parse_readonly_modifier(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<(Parsed, usize), ParseError> {
    read_readonly_modifier(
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

pub(super) fn read_readonly_modifier(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<(Parsed, usize), ParseError> {
    modifier(src, state, request, true)
}

#[cfg(test)]
mod tests {
    use super::{parse_optional_modifier, parse_readonly_modifier};
    use crate::full::{Context, Kind, Parser, Request};
    use crate::{Goal, LexError, Mode, ParseError, TokenKind};

    fn request() -> Request {
        Request {
            pos: 0,
            depth: 1,
            context: Context::root(),
        }
    }

    #[test]
    fn signs_own_their_span_and_leave_the_cursor_after_the_required_token() {
        let src = b" - /*\n*/ readonly + ?";
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request();
        q.context.ambient = true;
        let Ok((minus, stop)) = parse_readonly_modifier(src, &mut state, q) else {
            panic!("expected minus readonly")
        };
        assert_eq!((minus.span.start, minus.span.stop, stop), (1, 2, 17));
        assert!(matches!(
            state.node(minus.id).unwrap().kind,
            Kind::MinusToken
        ));
        assert!(state.node(minus.id).unwrap().context.ambient);
        q.pos = stop;
        let Ok((plus, end)) = parse_optional_modifier(src, &mut state, q) else {
            panic!("expected plus question")
        };
        assert_eq!((plus.span.start, plus.span.stop, end), (18, 19, src.len()));
        assert!(matches!(state.node(plus.id).unwrap().kind, Kind::PlusToken));
        assert_eq!(state.log.checkpoint(), 4);
        let keyword = state.log.token(1).unwrap();
        assert!(matches!(keyword.kind, TokenKind::KwReadonly));
        assert!(keyword.preceding_line_break());
        assert_eq!(keyword.span.stop, stop);
        let question = state.log.token(3).unwrap();
        assert!(matches!(question.goal, Goal::Normal));
        assert!(matches!(question.kind, TokenKind::Question));
    }

    #[test]
    fn unsigned_modifiers_consume_one_token_without_lookahead() {
        let mut state = Parser::empty(Mode::Ts);
        let Ok((keyword, stop)) = parse_readonly_modifier(b"readonly/*", &mut state, request())
        else {
            panic!("expected readonly")
        };
        assert_eq!((keyword.span.stop, stop), (8, 8));
        assert!(matches!(
            state.node(keyword.id).unwrap().kind,
            Kind::ReadonlyKeyword
        ));
        let Ok((question, stop)) = parse_optional_modifier(b"?/*", &mut state, request()) else {
            panic!("expected a question mark")
        };
        assert_eq!((question.span.stop, stop), (1, 1));
        assert!(matches!(
            state.node(question.id).unwrap().kind,
            Kind::QuestionToken
        ));
        for src in [b"??".as_slice(), b"?.x", b"--?", b"+="] {
            assert!(matches!(
                parse_optional_modifier(src, &mut state, request()),
                Err(ParseError::Miss)
            ));
        }
        assert_eq!(state.log.checkpoint(), 2);
    }

    #[test]
    fn a_sign_commits_errors_at_the_required_token() {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request();
        q.depth = 0;
        assert!(matches!(
            parse_optional_modifier(b"/*", &mut state, q),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_optional_modifier(b"+  ??", &mut state, request()),
            Err(ParseError::SyntaxError { offset: 3 })
        ));
        assert!(matches!(
            parse_readonly_modifier(b"-  ", &mut state, request()),
            Err(ParseError::SyntaxError { offset: 3 })
        ));
        assert!(matches!(
            parse_optional_modifier(b"- /*", &mut state, request()),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 4
            }))
        ));
    }

    #[test]
    fn readonly_escapes_respect_the_type_probe_in_both_positions() {
        let mut state = Parser::empty(Mode::Tsx);
        for (src, offset) in [(b" re\\u0061donly".as_slice(), 1), (b"+ re\\u{61}donly", 2)] {
            let mut q = request();
            assert!(matches!(
                parse_readonly_modifier(src, &mut state, q),
                Err(ParseError::SyntaxError { offset: at }) if at == offset
            ));
            q.context.type_probe = true;
            let Ok((node, stop)) = parse_readonly_modifier(src, &mut state, q) else {
                panic!("expected a speculative readonly modifier")
            };
            assert!(state.node(node.id).unwrap().context.type_probe);
            assert_eq!(stop, src.len());
        }
    }

    fn active(src: &[u8]) -> super::Input<'_, '_> {
        super::Input {
            src,
            entry: Some(0),
            ahead: None,
            javascript: None,
        }
    }

    #[test]
    fn active_signed_modifiers_preserve_both_cursor_and_sign_end() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let mut q = request();
            q.pos = 1;
            assert!(matches!(
                super::read_optional_modifier(active(b"X\n* +\n* !"), &mut state, q),
                Err(ParseError::SyntaxError { offset: 8 })
            ));
            assert_eq!(state.log.checkpoint(), 0);
            let src = b"X\n* +\n* readonly";
            let Ok((sign, stop)) = super::read_readonly_modifier(active(src), &mut state, q) else {
                panic!("expected active signed")
            };
            assert_eq!((sign.span.start, sign.span.stop, stop), (4, 5, src.len()));
            let Ok((sign, stop)) =
                super::read_optional_modifier(active(b"X\n* -\n* ?"), &mut state, q)
            else {
                panic!("expected active signed")
            };
            assert_eq!((sign.span.start, sign.span.stop, stop), (4, 5, 9));
            assert_eq!(state.log.checkpoint(), 4);
            assert!(state.log.token(3).unwrap().preceding_line_break());
        }
    }
}
