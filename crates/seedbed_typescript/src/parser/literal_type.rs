use crate::error::ParseError;
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::primary::{ordinary_literal, record};
use crate::parser::reader::{Input, probe, scan};
use crate::parser::type_word::invalid_escape;
use crate::scanner::number_lead;
use crate::scanner::trivia::scan_leading;
use crate::source::read_byte;
use crate::text::Span;
use crate::token::{Goal, Token, TokenFlags, TokenKind};

pub(super) fn number_ahead(src: &[u8], pos: usize) -> bool {
    let Ok((_, start)) = scan_leading(src, pos) else {
        return false;
    };
    match read_byte(src, start) {
        Some(first) => number_lead(src, &first),
        None => false,
    }
}

pub(super) fn read_number_ahead(src: Input<'_, '_>, pos: usize, mode: crate::Mode) -> bool {
    number_ahead(src.src, probe(src, pos, mode))
}

fn invalid_keyword(context: Context, kind: TokenKind, flags: TokenFlags) -> bool {
    matches!(
        kind,
        TokenKind::KwNull | TokenKind::KwTrue | TokenKind::KwFalse
    ) && invalid_escape(context, flags)
}

fn literal_wrapper(
    state: &mut Parser,
    context: Context,
    child: Parsed,
) -> Result<Parsed, ParseError> {
    state.push(Node {
        span: child.span,
        context,
        kind: Kind::LiteralType(child.id),
    })
}

fn unsigned_literal(
    state: &mut Parser,
    context: Context,
    item: Token,
    kind: Kind,
) -> Result<Parsed, ParseError> {
    let child = record(state, context, item, kind)?;
    literal_wrapper(state, context, child)
}

fn negative_literal(
    src: Input<'_, '_>,
    state: &mut Parser,
    context: Context,
    minus: Token,
) -> Result<Parsed, ParseError> {
    if !read_number_ahead(src, minus.span.stop, state.mode) {
        return Err(ParseError::Miss);
    }
    let item = match scan(src, minus.span.stop, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    let kind = if item.kind == TokenKind::NumericLiteral {
        Kind::NumericLiteral
    } else if item.kind == TokenKind::BigIntLiteral {
        Kind::BigIntLiteral
    } else {
        return Err(ParseError::Miss);
    };
    let start = minus.span.start;
    state.log.push(minus)?;
    let child = record(state, context, item, kind)?;
    let unary = state.push(Node {
        span: Span {
            start,
            stop: child.span.stop,
        },
        context,
        kind: Kind::PrefixUnaryExpression {
            operator: TokenKind::Minus,
            operand: child.id,
        },
    })?;
    literal_wrapper(state, context, unary)
}

pub fn parse_literal_type(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_literal_type(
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

pub(super) fn read_literal_type(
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
    if item.kind == TokenKind::Minus {
        return negative_literal(src, state, request.context, item);
    }
    if item.kind == TokenKind::NoSubstitutionTemplateLiteral {
        return unsigned_literal(
            state,
            request.context,
            item,
            Kind::NoSubstitutionTemplateLiteral,
        );
    }
    let Some(kind) = ordinary_literal(item.kind, item.flags.braced) else {
        return Err(ParseError::Miss);
    };
    if invalid_keyword(request.context, item.kind, item.flags) {
        return Err(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    unsigned_literal(state, request.context, item, kind)
}

#[cfg(test)]
mod tests {
    use super::parse_literal_type;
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
    fn signed_types_keep_the_operator_and_the_numeric_leaf() {
        let mut state = Parser::empty(Mode::Tsx);
        for (src, bigint) in [(" - /*π*/ .5", false), (" - /*π*/ 2n", true)] {
            let at = state.log.checkpoint();
            let Ok(root) = parse_literal_type(src.as_bytes(), &mut state, request()) else {
                panic!("expected signed literal")
            };
            assert_eq!((root.span.start, root.span.stop), (1, src.len()));
            let Kind::LiteralType(id) = state.node(root.id).unwrap().kind else {
                panic!("expected literal type")
            };
            let unary = state.node(id).unwrap();
            assert_eq!((unary.span.start, unary.span.stop), (1, src.len()));
            let Kind::PrefixUnaryExpression {
                operator: TokenKind::Minus,
                operand,
            } = unary.kind
            else {
                panic!("expected unary minus")
            };
            let number = state.node(operand).unwrap();
            assert_eq!((number.span.start, number.span.stop), (10, src.len()));
            assert!(matches!(number.kind, Kind::BigIntLiteral) == bigint);
            assert!(matches!(number.kind, Kind::NumericLiteral) != bigint);
            assert_eq!(state.log.checkpoint(), at + 2);
            assert!(matches!(
                state.log.token(at).unwrap().kind,
                TokenKind::Minus
            ));
        }
    }

    #[test]
    fn only_a_numeric_lead_commits_to_the_signed_operand() {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request();
        q.depth = 0;
        assert!(matches!(
            parse_literal_type(b"/*", &mut state, q),
            Err(ParseError::Exhausted)
        ));
        for src in ["-", "-.x", "-#", "- /*", "-'x", "+1", "/x/", "`${x}`"] {
            assert!(matches!(
                parse_literal_type(src.as_bytes(), &mut state, request()),
                Err(ParseError::Miss)
            ));
        }
        assert!(matches!(
            parse_literal_type(b"-0x >", &mut state, request()),
            Err(ParseError::Lexical(LexError::HexDigitExpected {
                offset: 3
            }))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn keyword_escapes_are_deferred_only_in_type_probes() {
        let mut state = Parser::empty(Mode::Ts);
        let mut probe = request();
        probe.context.type_probe = true;
        for src in [r" n\u0075ll", r" tr\u{75}e", r" f\u0061lse"] {
            assert!(matches!(
                parse_literal_type(src.as_bytes(), &mut state, request()),
                Err(ParseError::SyntaxError { offset: 1 })
            ));
            assert!(parse_literal_type(src.as_bytes(), &mut state, probe).is_ok());
        }
        for src in [r"'\u{61}'", r"`\8`"] {
            let at = state.log.checkpoint();
            assert!(parse_literal_type(src.as_bytes(), &mut state, request()).is_ok());
            assert!(matches!(state.log.token(at).unwrap().goal, Goal::Normal));
        }
        assert_eq!(state.log.checkpoint(), 5);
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
    fn active_numeric_probe_uses_the_same_cursor_as_the_operand() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let mut q = request();
            q.pos = 1;
            for text in ["X\n* -\n* /*", "X\n* -\n* .x"] {
                assert!(matches!(
                    super::read_literal_type(active(text.as_bytes()), &mut state, q),
                    Err(ParseError::Miss)
                ));
            }
            assert!(matches!(
                super::read_literal_type(active(b"X\n* -\n* 0x >"), &mut state, q),
                Err(ParseError::Lexical(LexError::HexDigitExpected {
                    offset: 10
                }))
            ));
            assert_eq!(state.log.checkpoint(), 0);
            let src = b"X\n* -\n* 12n";
            let Ok(root) = super::read_literal_type(active(src), &mut state, q) else {
                panic!("expected active literal type")
            };
            assert_eq!((root.span.start, root.span.stop), (4, src.len()));
            assert_eq!(state.log.checkpoint(), 2);
            let operand = state.log.token(1).unwrap();
            assert!(operand.kind == TokenKind::BigIntLiteral);
            assert_eq!(operand.span.start, 8);
            assert!(operand.preceding_line_break());
        }
    }
}
