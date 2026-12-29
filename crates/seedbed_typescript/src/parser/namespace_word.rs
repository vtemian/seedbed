use crate::error::{ParseError, cut};
use crate::name_role::NameRole;
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::named::{property_word, read_module_export_name};
use crate::parser::primary::{permits_reference, read_identifier_reference};
use crate::parser::reader::{Input, scan};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

pub(super) fn allowed_name(ctx: Context, kind: TokenKind, exporting: bool) -> bool {
    let allowed = if exporting {
        property_word(kind) || kind == TokenKind::StringLiteral
    } else {
        NameRole::Ordinary.accepts(kind) && permits_reference(ctx, kind)
    };
    allowed || kind == TokenKind::Eof
}

pub(super) fn read_namespace_name(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    exporting: bool,
) -> Result<Parsed, ParseError> {
    let next = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if !allowed_name(request.context, next.kind, exporting) {
        return Err(ParseError::SyntaxError {
            offset: next.span.start,
        });
    }
    let name = if exporting {
        read_module_export_name(src, state, request)
    } else {
        read_identifier_reference(src, state, request)
    };
    cut(name, request.pos)
}

fn namespace_word(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    exporting: bool,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let star = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if star.kind != TokenKind::Star {
        return Err(ParseError::Miss);
    }
    let keyword = match scan(src, star.span.stop, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if keyword.kind != TokenKind::KwAs {
        if exporting {
            return Err(ParseError::Miss);
        }
        return Err(ParseError::SyntaxError {
            offset: keyword.span.start,
        });
    }
    if invalid_escape(request.context, keyword.flags) {
        return Err(ParseError::SyntaxError {
            offset: keyword.span.start,
        });
    }
    let start = star.span.start;
    let inner = Request {
        pos: keyword.span.stop,
        depth: request.depth - 1,
        ..request
    };
    state.log.push(star)?;
    state.log.push(keyword)?;
    let name = read_namespace_name(src, state, inner, exporting)?;
    let kind = if exporting {
        Kind::NamespaceExport(name.id)
    } else {
        Kind::NamespaceImport(name.id)
    };
    state.push(Node {
        span: Span {
            start,
            stop: name.span.stop,
        },
        context: request.context,
        kind,
    })
}

pub fn parse_namespace_import(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_namespace_import(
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

pub(super) fn read_namespace_import(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    namespace_word(src, state, request, false)
}

pub fn parse_namespace_export(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_namespace_export(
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

pub(super) fn read_namespace_export(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    namespace_word(src, state, request, true)
}

#[cfg(test)]
mod tests {
    use super::{parse_namespace_export, parse_namespace_import};
    use crate::full::{Context, Kind, Parser, Request};
    use crate::{LexError, Mode, ParseError, TokenKind};

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn only_a_namespace_export_can_decline_a_star_without_as() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"* as x * from 'm'";
        let Ok(first) = parse_namespace_import(src, &mut state, request(2)) else {
            panic!("expected a namespace import")
        };
        let Kind::NamespaceImport(id) = state.node(first.id).unwrap().kind else {
            panic!("expected an import node")
        };
        assert_eq!((first.span.start, first.span.stop), (0, 6));
        assert_eq!(state.node(id).unwrap().span.start, 5);
        let mut q = request(1);
        q.pos = first.span.stop;
        assert!(matches!(
            parse_namespace_export(src, &mut state, q),
            Err(ParseError::Miss)
        ));
        assert_eq!(state.log.checkpoint(), 3);
        assert!(matches!(
            parse_namespace_import(src, &mut state, q),
            Err(ParseError::SyntaxError { offset: 9 })
        ));
        assert!(matches!(
            state.log.token(2).unwrap().kind,
            TokenKind::Identifier
        ));
    }

    #[test]
    fn imports_require_a_contextual_reference_but_exports_allow_module_names() {
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(4);
        q.context.await_context = true;
        for src in [b"* as await".as_slice(), b"* as #x", b"* as 'x'"] {
            assert!(matches!(
                parse_namespace_import(src, &mut state, q),
                Err(ParseError::SyntaxError { offset: 5 })
            ));
            let Ok(item) = parse_namespace_export(src, &mut state, q) else {
                panic!("expected a namespace export")
            };
            assert_eq!(item.span.stop, src.len());
            assert!(state.node(item.id).unwrap().context.await_context);
        }
    }

    #[test]
    fn namespace_export_spans_the_star_through_the_quoted_child() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"  *\nas 'x' from 'm'";
        let Ok(item) = parse_namespace_export(src, &mut state, request(4)) else {
            panic!("expected a quoted export")
        };
        let Kind::NamespaceExport(id) = state.node(item.id).unwrap().kind else {
            panic!("expected an export node")
        };
        let child = state.node(id).unwrap();
        assert!(matches!(child.kind, Kind::StringLiteral { .. }));
        assert_eq!((child.span.start, child.span.stop), (7, 10));
        assert_eq!((item.span.start, item.span.stop), (2, 10));
        assert!(matches!(state.log.token(0).unwrap().kind, TokenKind::Star));
        assert!(matches!(state.log.token(1).unwrap().kind, TokenKind::KwAs));
        assert_eq!(state.log.checkpoint(), 3);
    }

    #[test]
    fn escaped_as_is_checked_before_the_name_except_during_a_type_probe() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b"* \\u0061s x";
        let mut q = request(4);
        assert!(matches!(
            parse_namespace_export(src, &mut state, q),
            Err(ParseError::SyntaxError { offset: 2 })
        ));
        let saved = state.log.checkpoint();
        q.context.type_probe = true;
        let Ok(item) = parse_namespace_import(src, &mut state, q) else {
            panic!("expected the type probe to allow the escape")
        };
        assert!(state.node(item.id).unwrap().context.type_probe);
        assert!(state.log.token(saved + 1).unwrap().flags.fixed);
    }

    #[test]
    fn name_validation_precedes_child_depth_and_eof_uses_the_cut() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_namespace_import(b"/*", &mut state, request(0)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_namespace_export(b"* as /*", &mut state, request(1)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 7
            }))
        ));
        assert!(matches!(
            parse_namespace_export(b"* as  1", &mut state, request(1)),
            Err(ParseError::SyntaxError { offset: 6 })
        ));
        assert!(matches!(
            parse_namespace_import(b"* as x", &mut state, request(1)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_namespace_export(b"* as 'x'", &mut state, request(3)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_namespace_export(b"* as   ", &mut state, request(4)),
            Err(ParseError::SyntaxError { offset: 4 })
        ));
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
    fn logical_star_is_distinct_from_the_skipped_prefix() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let q = Request {
                pos: 1,
                ..request(4)
            };
            let src = b"x\n* *\n* as\n* 'p'";
            let Ok(item) = super::read_namespace_export(active(src), &mut state, q) else {
                panic!("expected a namespace export")
            };
            assert_eq!((item.span.start, item.span.stop), (4, src.len()));
            assert_eq!(state.log.checkpoint(), 3);
            for (index, start) in [(0, 4), (1, 8), (2, 13)] {
                let t = state.log.token(index).unwrap();
                assert_eq!(t.span.start, start);
                assert!(t.preceding_line_break());
            }
            let input = active(b"x\n* *\n* as\n* Name");
            assert!(super::read_namespace_import(input, &mut state, q).is_ok());
            assert_eq!(state.log.checkpoint(), 6);
            let input = active(b"x\n* *\n* from");
            assert!(matches!(
                super::read_namespace_export(input, &mut state, q),
                Err(ParseError::Miss)
            ));
            assert!(matches!(
                super::read_namespace_import(input, &mut state, q),
                Err(ParseError::SyntaxError { offset: 8 })
            ));
            assert_eq!(state.log.checkpoint(), 6);
        }
    }

    #[test]
    fn an_entry_star_is_never_skipped_and_lookahead_precedes_depth() {
        let mut state = Parser::empty(Mode::Ts);
        let q = request(1);
        assert!(matches!(
            super::read_namespace_import(active(b"\n* as\n* #p"), &mut state, q),
            Err(ParseError::SyntaxError { offset: 8 })
        ));
        assert!(matches!(
            super::read_namespace_import(active(b"\n* as\n* value"), &mut state, q),
            Err(ParseError::Exhausted)
        ));
    }
}
