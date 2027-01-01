use crate::error::ParseError;
use crate::parser::full::{Context, Kind, Parsed, Parser, Request};
use crate::parser::named::property_word;
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::type_word::invalid_escape;
use crate::token::{Goal, Mode, TokenKind};

pub(super) fn modifier_kind(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::KwAbstract
            | TokenKind::KwAccessor
            | TokenKind::KwAsync
            | TokenKind::KwConst
            | TokenKind::KwDeclare
            | TokenKind::KwDefault
            | TokenKind::KwExport
            | TokenKind::KwIn
            | TokenKind::KwOut
            | TokenKind::KwOverride
            | TokenKind::KwPrivate
            | TokenKind::KwProtected
            | TokenKind::KwPublic
            | TokenKind::KwReadonly
            | TokenKind::KwStatic
    )
}

fn can_follow_modifier(kind: TokenKind) -> bool {
    property_word(kind)
        || matches!(
            kind,
            TokenKind::StringLiteral
                | TokenKind::NumericLiteral
                | TokenKind::BigIntLiteral
                | TokenKind::LeftBracket
                | TokenKind::LeftBrace
                | TokenKind::Star
                | TokenKind::Ellipsis
        )
}

fn can_follow_export(kind: TokenKind) -> bool {
    kind == TokenKind::At
        || (kind != TokenKind::Star
            && kind != TokenKind::KwAs
            && kind != TokenKind::LeftBrace
            && can_follow_modifier(kind))
}

fn can_follow_static(kind: TokenKind, stop_at_block: bool) -> bool {
    can_follow_modifier(kind) && !(stop_at_block && kind == TokenKind::LeftBrace)
}

fn same_line(src: Input<'_, '_>, pos: usize, mode: Mode, kind: TokenKind) -> bool {
    let Ok(next) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    !next.preceding_line_break() && next.kind == kind
}

fn is_default_target(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::KwClass | TokenKind::KwFunction | TokenKind::KwInterface | TokenKind::At
    )
}

pub(super) fn read_default_follows(src: Input<'_, '_>, pos: usize, mode: Mode) -> bool {
    let Ok(next) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    if next.kind == TokenKind::KwAbstract {
        same_line(src, next.span.stop, mode, TokenKind::KwClass)
    } else if next.kind == TokenKind::KwAsync {
        same_line(src, next.span.stop, mode, TokenKind::KwFunction)
    } else {
        is_default_target(next.kind)
    }
}

fn export_follows(src: Input<'_, '_>, pos: usize, mode: Mode) -> bool {
    let Ok(next) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    if next.kind == TokenKind::KwDefault {
        read_default_follows(src, next.span.stop, mode)
    } else if next.kind == TokenKind::KwType {
        match scan(src, next.span.stop, Goal::Normal, mode) {
            Ok(after) => can_follow_export(after.kind),
            Err(_) => false,
        }
    } else {
        can_follow_export(next.kind)
    }
}

fn modifier_follows(
    src: Input<'_, '_>,
    pos: usize,
    mode: Mode,
    context: Context,
    kind: TokenKind,
) -> bool {
    if kind == TokenKind::KwDefault {
        return read_default_follows(src, pos, mode);
    }
    if kind == TokenKind::KwExport {
        return export_follows(src, pos, mode);
    }
    let Ok(next) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    if kind == TokenKind::KwConst {
        if context.permit_const_modifier {
            !next.preceding_line_break() && can_follow_modifier(next.kind)
        } else {
            next.kind == TokenKind::KwEnum
        }
    } else if kind == TokenKind::KwStatic {
        can_follow_static(next.kind, context.stop_at_static_block)
    } else {
        !next.preceding_line_break() && can_follow_modifier(next.kind)
    }
}

pub(super) fn read_modifier(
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
    let kind = item.kind;
    if !modifier_kind(kind) {
        return Err(ParseError::Miss);
    }
    if !modifier_follows(src, item.span.stop, state.mode, request.context, kind) {
        return Err(ParseError::Miss);
    }
    if invalid_escape(request.context, item.flags) {
        return Err(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    record(state, request.context, item, Kind::Modifier(kind))
}

pub fn parse_modifier(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_modifier(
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
    use super::parse_modifier;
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
    fn the_modifier_alone_is_committed() {
        let mut state = Parser::empty(Mode::Tsx);
        for (src, kind, stop) in [
            ("abstract class", TokenKind::KwAbstract, 8),
            ("accessor #x", TokenKind::KwAccessor, 8),
            ("async *", TokenKind::KwAsync, 5),
            ("const\nenum", TokenKind::KwConst, 5),
            ("declare function", TokenKind::KwDeclare, 7),
            ("default\ninterface", TokenKind::KwDefault, 7),
            ("export default async function", TokenKind::KwExport, 6),
            ("in T", TokenKind::KwIn, 2),
            ("out ...", TokenKind::KwOut, 3),
            ("override [x]", TokenKind::KwOverride, 8),
            ("private 'x'", TokenKind::KwPrivate, 7),
            ("protected 1n", TokenKind::KwProtected, 9),
            ("public 1", TokenKind::KwPublic, 6),
            ("readonly {", TokenKind::KwReadonly, 8),
            ("static\nx", TokenKind::KwStatic, 6),
        ] {
            let at = state.log.checkpoint();
            let Ok(key) = parse_modifier(src.as_bytes(), &mut state, request()) else {
                panic!("expected a modifier for {src}")
            };
            assert!(matches!(state.node(key.id).unwrap().kind, Kind::Modifier(k) if k == kind));
            assert_eq!((key.span.start, key.span.stop), (0, stop));
            assert_eq!(state.log.checkpoint(), at + 1);
            assert!(matches!(state.log.token(at).unwrap().goal, Goal::Normal));
        }
    }

    #[test]
    fn const_and_static_depend_on_their_surrounding_context() {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request();
        assert!(matches!(
            parse_modifier(b"const x", &mut state, q),
            Err(ParseError::Miss)
        ));
        q.context.permit_const_modifier = true;
        assert!(parse_modifier(b"const x", &mut state, q).is_ok());
        assert!(matches!(
            parse_modifier(b"const\nenum", &mut state, q),
            Err(ParseError::Miss)
        ));
        assert!(parse_modifier(b"static\n{", &mut state, q).is_ok());
        q.context.stop_at_static_block = true;
        assert!(matches!(
            parse_modifier(b"static\n{", &mut state, q),
            Err(ParseError::Miss)
        ));
        assert!(parse_modifier(b"static\nx", &mut state, q).is_ok());
        assert_eq!(state.log.checkpoint(), 3);
    }

    #[test]
    fn export_and_default_lookahead_can_cross_only_certain_line_breaks() {
        let mut state = Parser::empty(Mode::Tsx);
        for src in [
            "export default abstract class",
            "export type T",
            "export @d",
            "export\ninterface",
            "default @d",
            "default\nasync function",
        ] {
            assert!(parse_modifier(src.as_bytes(), &mut state, request()).is_ok());
        }
        for src in [
            "export as",
            "export {",
            "export *",
            "export type {",
            "export type /*",
            "export default x",
            "export default async /*",
            "default abstract\nclass",
            "default async /*\n*/ function",
            "readonly\nx",
            "async /*\n*/ function",
        ] {
            assert!(matches!(
                parse_modifier(src.as_bytes(), &mut state, request()),
                Err(ParseError::Miss)
            ));
        }
        assert_eq!(state.log.checkpoint(), 6);
    }

    #[test]
    fn escapes_are_validated_only_after_successful_lookahead() {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request();
        q.depth = 0;
        assert!(matches!(
            parse_modifier(b"/*", &mut state, q),
            Err(ParseError::Exhausted)
        ));
        q.depth = 1;
        assert!(matches!(
            parse_modifier(b"/*", &mut state, q),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 2
            }))
        ));
        for src in [r"o\u0075t>", r"o\u0075t /*", r"c\u006fnst x", "type T"] {
            assert!(matches!(
                parse_modifier(src.as_bytes(), &mut state, q),
                Err(ParseError::Miss)
            ));
        }
        let src = br" o\u{75}t T";
        assert!(matches!(
            parse_modifier(src, &mut state, q),
            Err(ParseError::SyntaxError { offset: 1 })
        ));
        assert_eq!(state.log.checkpoint(), 0);
        q.context.type_probe = true;
        assert!(parse_modifier(src, &mut state, q).is_ok());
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
    fn active_export_uses_the_line_break_before_the_target() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let mut q = request();
            q.pos = 1;
            assert!(matches!(
                super::read_modifier(
                    active(b"X\n* export default async\n* function"),
                    &mut state,
                    q
                ),
                Err(ParseError::Miss)
            ));
            let src = b"X\n* export\n* default async function";
            let Ok(key) = super::read_modifier(active(src), &mut state, q) else {
                panic!("expected export before default async function")
            };
            assert_eq!((key.span.start, key.span.stop), (4, 10));
            assert_eq!(state.log.checkpoint(), 1);
            let word = state.log.token(0).unwrap();
            assert!(word.kind == TokenKind::KwExport);
            assert!(word.preceding_line_break());
        }
    }
}
