use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::token::{Goal, Token, TokenKind};

pub(super) fn record(
    state: &mut Parser,
    context: Context,
    item: Token,
    kind: Kind,
) -> Result<Parsed, ParseError> {
    let span = item.span;
    state.log.push(item)?;
    state.push(Node {
        span,
        context,
        kind,
    })
}

pub(super) fn permits_reference(ctx: Context, kind: TokenKind) -> bool {
    !(ctx.await_context && kind == TokenKind::KwAwait
        || ctx.yield_context && kind == TokenKind::KwYield)
}

fn name(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    role: NameRole,
    reference: bool,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let item = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if !role.accepts(item.kind) {
        return Err(ParseError::Miss);
    }
    if reference && !permits_reference(request.context, item.kind) {
        return Err(ParseError::Miss);
    }
    record(state, request.context, item, Kind::Identifier)
}

pub fn parse_binding_identifier(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_binding_identifier(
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

pub(super) fn read_binding_identifier(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    name(src, state, request, NameRole::Ordinary, false)
}

pub fn parse_property_identifier(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_property_identifier(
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

pub(super) fn read_property_identifier(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    name(src, state, request, NameRole::Property, false)
}

pub fn parse_identifier_reference(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_identifier_reference(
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

pub(super) fn read_identifier_reference(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    name(src, state, request, NameRole::Ordinary, true)
}

pub fn parse_label_identifier(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_label_identifier(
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

pub(super) fn read_label_identifier(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    name(src, state, request, NameRole::Ordinary, true)
}

pub(super) fn read_fixed_leaf(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    expected: TokenKind,
    kind: Kind,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let item = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if item.kind == expected {
        record(state, request.context, item, kind)
    } else {
        Err(ParseError::Miss)
    }
}

pub fn parse_this_expression(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_this_expression(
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

pub(super) fn read_this_expression(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_fixed_leaf(src, state, request, TokenKind::KwThis, Kind::ThisKeyword)
}

pub fn parse_super_keyword(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_super_keyword(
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

pub(super) fn read_super_keyword(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_fixed_leaf(src, state, request, TokenKind::KwSuper, Kind::SuperKeyword)
}

pub fn parse_private_name(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_private_name(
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

pub(super) fn read_private_name(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_fixed_leaf(
        src,
        state,
        request,
        TokenKind::PrivateIdentifier,
        Kind::PrivateIdentifier,
    )
}

pub(super) fn ordinary_literal(k: TokenKind, braced: bool) -> Option<Kind> {
    if k == TokenKind::KwNull {
        Some(Kind::NullKeyword)
    } else if k == TokenKind::KwTrue {
        Some(Kind::TrueKeyword)
    } else if k == TokenKind::KwFalse {
        Some(Kind::FalseKeyword)
    } else if k == TokenKind::NumericLiteral {
        Some(Kind::NumericLiteral)
    } else if k == TokenKind::BigIntLiteral {
        Some(Kind::BigIntLiteral)
    } else if k == TokenKind::StringLiteral {
        Some(Kind::StringLiteral {
            extended_unicode_escape: braced,
        })
    } else {
        None
    }
}

pub fn parse_literal(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_literal(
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

pub(super) fn read_literal(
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
    if let Some(kind) = ordinary_literal(item.kind, item.flags.braced) {
        return record(state, request.context, item, kind);
    }
    if !(item.kind == TokenKind::Slash || item.kind == TokenKind::SlashAssign) {
        return Err(ParseError::Miss);
    }
    let regex = match scan(src, request.pos, Goal::Regex, state.mode) {
        Ok(regex) => regex,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if regex.kind == TokenKind::Regex {
        record(
            state,
            request.context,
            regex,
            Kind::RegularExpressionLiteral,
        )
    } else {
        Err(ParseError::Miss)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        parse_binding_identifier, parse_identifier_reference, parse_label_identifier,
        parse_literal, parse_private_name, parse_property_identifier,
    };
    use crate::full::{Context, Kind, Parser, Request};
    use crate::{Goal, LexError, Mode, ParseError, TokenKind};

    #[test]
    fn only_a_successful_rescan_commits_a_regex() {
        let req = Request {
            pos: 0,
            depth: 1,
            context: Context::root(),
        };
        let mut state = Parser::empty(Mode::Tsx);
        assert!(matches!(
            parse_literal(b" /* t */ /=x", &mut state, req),
            Err(ParseError::Lexical(LexError::UnterminatedRegex {
                offset: 9
            }))
        ));
        assert!(matches!(
            parse_literal(b" identifier", &mut state, req),
            Err(ParseError::Miss)
        ));
        let Ok(parsed) = parse_literal(b" /* t */ /=x/g", &mut state, req) else {
            panic!("expected a regex")
        };
        assert_eq!((parsed.span.start, parsed.span.stop), (9, 14));
        assert_eq!(state.log.checkpoint(), 1);
        let token = state.log.token(0).unwrap();
        assert!(matches!(token.goal, Goal::Regex));
        assert_eq!(token.leading.len(), 3);
    }

    #[test]
    fn leaf_context_and_escape_flags_survive_the_commit() {
        let mut req = Request {
            pos: 0,
            depth: 1,
            context: Context::root(),
        };
        req.context.ambient = true;
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_private_name(b"'\\u{41}'", &mut state, req),
            Err(ParseError::Miss)
        ));
        let Ok(parsed) = parse_literal(b"'\\u{41}'", &mut state, req) else {
            panic!("expected a string")
        };
        let node = state.node(parsed.id).unwrap();
        assert!(node.context.ambient);
        assert!(matches!(
            node.kind,
            Kind::StringLiteral {
                extended_unicode_escape: true
            }
        ));
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn context_restrictions_leave_the_live_prefix_intact() {
        let src = b"x /* t */ aw\\u0061it yield class";
        let ctx = Context {
            yield_context: true,
            await_context: true,
            ..Context::root()
        };
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let mut req = Request {
                pos: 0,
                depth: 1,
                context: ctx,
            };
            let Ok(x) = parse_identifier_reference(src, &mut state, req) else {
                panic!("expected an ordinary identifier")
            };
            req.pos = x.span.stop;
            assert!(matches!(
                parse_identifier_reference(src, &mut state, req),
                Err(ParseError::Miss)
            ));
            assert_eq!(state.log.checkpoint(), 1);
            let Ok(aw) = parse_binding_identifier(src, &mut state, req) else {
                panic!("expected a binding")
            };
            let token = state.log.token(1).unwrap();
            assert!(matches!(token.kind, TokenKind::KwAwait) && token.flags.fixed);
            assert!(state.node(aw.id).unwrap().context.await_context);
            req.pos = aw.span.stop;
            assert!(matches!(
                parse_label_identifier(src, &mut state, req),
                Err(ParseError::Miss)
            ));
            assert_eq!(state.log.checkpoint(), 2);
            req.context = Context::root();
            let Ok(label) = parse_label_identifier(src, &mut state, req) else {
                panic!("expected a label outside a generator")
            };
            req.pos = label.span.stop;
            assert!(matches!(
                parse_binding_identifier(src, &mut state, req),
                Err(ParseError::Miss)
            ));
            assert!(parse_property_identifier(src, &mut state, req).is_ok());
            assert_eq!(state.log.checkpoint(), 4);
        }
    }

    #[test]
    fn exhausted_calls_do_not_scan_or_commit_tokens() {
        let mut state = Parser::empty(Mode::Ts);
        let mut req = Request {
            pos: 1,
            depth: 0,
            context: Context::root(),
        };
        assert!(matches!(
            parse_binding_identifier(b"x/*", &mut state, req),
            Err(ParseError::Exhausted)
        ));
        req.depth = 1;
        assert!(matches!(
            parse_binding_identifier(b"x/*", &mut state, req),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 3
            }))
        ));
        assert_eq!(state.log.checkpoint(), 0);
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
    fn active_names_and_regexes_commit_only_the_winning_token() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let q = Request {
                pos: 1,
                depth: 1,
                context: Context::root(),
            };
            let mut state = Parser::empty(mode);
            assert!(super::read_binding_identifier(active(b"X\n* x"), &mut state, q).is_ok());
            assert!(super::read_private_name(active(b"X\n* #k"), &mut state, q).is_ok());
            assert!(matches!(
                super::read_literal(active(b"X\n* /x"), &mut state, q),
                Err(ParseError::Lexical(LexError::UnterminatedRegex { .. }))
            ));
            assert_eq!(state.log.checkpoint(), 2);
            assert!(super::read_literal(active(b"X\n* /x/g"), &mut state, q).is_ok());
            assert_eq!(state.log.checkpoint(), 3);
            let token = state.log.token(2).unwrap();
            assert!(matches!(token.goal, Goal::Regex));
            assert!(token.kind == TokenKind::Regex);
            assert!(token.preceding_line_break());
        }
    }
}
