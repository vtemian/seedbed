use crate::error::ParseError;
use crate::parser::full::{Kind, Parsed, Parser, Request};
use crate::parser::primary::{read_fixed_leaf, record};
use crate::parser::reader::{Input, scan};
use crate::token::{Goal, TokenKind};

pub fn parse_empty_statement(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_empty_statement(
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

pub(super) fn read_empty_statement(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_fixed_leaf(
        src,
        state,
        request,
        TokenKind::Semicolon,
        Kind::EmptyStatement,
    )
}

pub fn parse_semicolon_element(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_semicolon_element(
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

pub(super) fn read_semicolon_element(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_fixed_leaf(
        src,
        state,
        request,
        TokenKind::Semicolon,
        Kind::SemicolonClassElement,
    )
}

pub fn parse_rest_binding(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_rest_binding(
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

pub(super) fn read_rest_binding(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_fixed_leaf(
        src,
        state,
        request,
        TokenKind::Ellipsis,
        Kind::DotDotDotToken,
    )
}

pub fn parse_rest_parameter(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_rest_parameter(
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

pub(super) fn read_rest_parameter(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_fixed_leaf(
        src,
        state,
        request,
        TokenKind::Ellipsis,
        Kind::DotDotDotToken,
    )
}

pub fn parse_jsdoc_all_type(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_jsdoc_all_type(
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

pub(super) fn read_jsdoc_all_type(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let item = match scan(src, request.pos, Goal::TypeDelimiter, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::Star {
        record(state, request.context, item, Kind::JsDocAllType)
    } else {
        Err(ParseError::Miss)
    }
}

pub fn parse_definite_assignment(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_definite_assignment(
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

pub(super) fn read_definite_assignment(
    src: Input<'_, '_>,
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
    if item.kind == TokenKind::Bang && !item.preceding_line_break() {
        record(state, request.context, item, Kind::ExclamationToken)
    } else {
        Err(ParseError::Miss)
    }
}

fn assignment_kind(k: TokenKind) -> bool {
    matches!(
        k,
        TokenKind::Equal
            | TokenKind::PlusAssign
            | TokenKind::MinusAssign
            | TokenKind::StarAssign
            | TokenKind::PowerAssign
            | TokenKind::SlashAssign
            | TokenKind::PercentAssign
            | TokenKind::LeftShiftAssign
            | TokenKind::RightShiftAssign
            | TokenKind::UnsignedRightShiftAssign
            | TokenKind::AmpersandAssign
            | TokenKind::BarAssign
            | TokenKind::CaretAssign
            | TokenKind::LogicalAndAssign
            | TokenKind::LogicalOrAssign
            | TokenKind::NullishAssign
    )
}

pub fn parse_assignment_operator(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_assignment_operator(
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

pub(super) fn read_assignment_operator(
    src: Input<'_, '_>,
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
    if assignment_kind(k) {
        record(state, request.context, item, Kind::Operator(k))
    } else {
        Err(ParseError::Miss)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        parse_assignment_operator, parse_definite_assignment, parse_empty_statement,
        parse_jsdoc_all_type, parse_rest_binding, parse_rest_parameter, parse_semicolon_element,
    };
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
    fn statement_and_class_semicolons_have_distinct_tree_kinds() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b"; ; ... ...";
        let mut q = request();
        let Ok(empty) = parse_empty_statement(src, &mut state, q) else {
            panic!("expected empty statement");
        };
        q.pos = empty.span.stop;
        let Ok(element) = parse_semicolon_element(src, &mut state, q) else {
            panic!("expected semicolon element");
        };
        q.pos = element.span.stop;
        let Ok(binding) = parse_rest_binding(src, &mut state, q) else {
            panic!("expected rest binding");
        };
        q.pos = binding.span.stop;
        let Ok(parameter) = parse_rest_parameter(src, &mut state, q) else {
            panic!("expected rest parameter");
        };
        assert!(matches!(
            state.node(empty.id).unwrap().kind,
            Kind::EmptyStatement
        ));
        assert!(matches!(
            state.node(element.id).unwrap().kind,
            Kind::SemicolonClassElement
        ));
        for node in [binding, parameter] {
            assert!(matches!(
                state.node(node.id).unwrap().kind,
                Kind::DotDotDotToken
            ));
        }
        assert_eq!(parameter.span.stop, src.len());
        assert_eq!(state.log.checkpoint(), 4);
    }

    #[test]
    fn bang_requires_the_same_line_even_in_a_comment() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_definite_assignment(b"/*\n*/!", &mut state, request()),
            Err(ParseError::Miss)
        ));
        assert!(parse_definite_assignment(b"/**/!", &mut state, request()).is_ok());
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn a_type_star_leaves_the_assignment_byte_to_the_next_read() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b" *=x";
        let mut q = request();
        let Ok(star) = parse_jsdoc_all_type(src, &mut state, q) else {
            panic!("expected jsdoc all type");
        };
        assert_eq!(star.span.stop, 2);
        assert!(matches!(
            state.log.token(0).unwrap().goal,
            Goal::TypeDelimiter
        ));
        q.pos = star.span.stop;
        let Ok(eq) = parse_assignment_operator(src, &mut state, q) else {
            panic!("expected assignment operator");
        };
        assert!(matches!(
            state.node(eq.id).unwrap().kind,
            Kind::Operator(TokenKind::Equal)
        ));
        assert_eq!(eq.span.stop, 3);
        assert_eq!(state.log.checkpoint(), 2);
    }

    #[test]
    fn assignment_uses_the_whole_normal_token() {
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request();
        q.depth = 0;
        assert!(matches!(
            parse_assignment_operator(b"/*", &mut state, q),
            Err(ParseError::Exhausted)
        ));
        q.depth = 1;
        assert!(matches!(
            parse_assignment_operator(b"/*", &mut state, q),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 2
            }))
        ));
        for bytes in [b"===".as_slice(), b">>>", b"??", b"=>"] {
            assert!(matches!(
                parse_assignment_operator(bytes, &mut state, q),
                Err(ParseError::Miss)
            ));
        }
        let Ok(item) = parse_assignment_operator(b">>>=x", &mut state, q) else {
            panic!("expected assignment operator");
        };
        assert_eq!(item.span.stop, 4);
        assert!(matches!(
            state.node(item.id).unwrap().kind,
            Kind::Operator(TokenKind::UnsignedRightShiftAssign)
        ));
        assert_eq!(state.log.checkpoint(), 1);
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
    fn active_stars_respect_the_requested_goal_and_line_break() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut q = request();
            q.pos = 1;
            let mut state = Parser::empty(mode);
            assert!(matches!(
                super::read_definite_assignment(active(b"X\n* !"), &mut state, q),
                Err(ParseError::Miss)
            ));
            assert!(super::read_rest_parameter(active(b"X\n* ..."), &mut state, q).is_ok());
            assert!(super::read_jsdoc_all_type(active(b"X\n*="), &mut state, q).is_ok());
            assert!(super::read_assignment_operator(active(b"X\n* +="), &mut state, q).is_ok());
            assert_eq!(state.log.checkpoint(), 3);
            let star = state.log.token(1).unwrap();
            assert!(matches!(star.goal, Goal::TypeDelimiter));
            assert!(star.kind == TokenKind::Star);
            assert_eq!((star.span.start, star.span.stop), (2, 3));
            assert!(state.log.token(2).unwrap().kind == TokenKind::PlusAssign);
        }
    }
}
