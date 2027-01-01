use crate::error::ParseError;
use crate::parser::full::{Kind, Node, Parsed, Parser, Request};
use crate::parser::jump::read_checked_stop;
use crate::parser::namespace_word::read_namespace_name;
use crate::parser::reader::{Input, scan};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};
use crate::trace::Trace;

fn export_keyword(
    src: Input<'_, '_>,
    mode: Mode,
    request: Request,
    kind: TokenKind,
    required: bool,
) -> Result<Token, ParseError> {
    let item = match scan(src, request.pos, Goal::Normal, mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if item.kind != kind {
        if required {
            return Err(ParseError::SyntaxError {
                offset: item.span.start,
            });
        }
        return Err(ParseError::Miss);
    }
    if invalid_escape(request.context, item.flags) {
        return Err(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    Ok(item)
}

fn push_head(
    log: &mut Trace,
    keyword: Token,
    marker: Token,
    namespace: Token,
) -> Result<(), ParseError> {
    log.push(keyword)?;
    log.push(marker)?;
    log.push(namespace)
}

fn export_namespace_tail(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    start: usize,
) -> Result<Parsed, ParseError> {
    let name = read_namespace_name(src, state, request, false)?;
    let stop = read_checked_stop(
        src,
        state,
        Request {
            pos: name.span.stop,
            ..request
        },
    )?;
    state.push(Node {
        span: Span { start, stop },
        context: request.context,
        kind: Kind::NamespaceExportDeclaration(name.id),
    })
}

pub fn parse_namespace_export_declaration(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_namespace_export_declaration(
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

pub(super) fn read_namespace_export_declaration(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let keyword = export_keyword(src, state.mode, request, TokenKind::KwExport, false)?;
    let marker = export_keyword(
        src,
        state.mode,
        Request {
            pos: keyword.span.stop,
            ..request
        },
        TokenKind::KwAs,
        false,
    )?;
    let namespace = export_keyword(
        src,
        state.mode,
        Request {
            pos: marker.span.stop,
            ..request
        },
        TokenKind::KwNamespace,
        true,
    )?;
    let start = keyword.span.start;
    let inner = Request {
        pos: namespace.span.stop,
        depth: request.depth - 1,
        ..request
    };
    push_head(&mut state.log, keyword, marker, namespace)?;
    export_namespace_tail(src, state, inner, start)
}

#[cfg(test)]
mod tests {
    use super::parse_namespace_export_declaration as parse;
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
    fn namespace_export_preserves_the_outer_context_and_owns_the_semicolon() {
        let src = b"  export\nas namespace  N /*x*/ ;";
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request(2);
        q.context.ambient = true;
        let Ok(item) = parse(src, &mut state, q) else {
            panic!("expected an ambient namespace export")
        };
        let node = state.node(item.id).unwrap();
        let Kind::NamespaceExportDeclaration(id) = node.kind else {
            panic!("expected a namespace export declaration")
        };
        let child = state.node(id).unwrap();
        assert!(node.context.ambient && child.context.ambient);
        assert!(!child.context.await_context);
        assert!(matches!(child.kind, Kind::Identifier));
        assert_eq!((child.span.start, child.span.stop), (23, 24));
        assert_eq!((item.span.start, item.span.stop), (2, src.len()));
        assert_eq!(state.log.checkpoint(), 5);
        assert!(matches!(state.log.token(1).unwrap().kind, TokenKind::KwAs));
        assert!(matches!(
            state.log.token(4).unwrap().kind,
            TokenKind::Semicolon
        ));
    }

    #[test]
    fn only_export_as_commits_to_the_namespace_keyword() {
        let mut state = Parser::empty(Mode::Tsx);
        let Ok(item) = parse(b"export as namespace X;", &mut state, request(2)) else {
            panic!("expected a namespace export")
        };
        let saved = state.log.checkpoint();
        for src in [
            b"namespace X {}".as_slice(),
            b"export *",
            b"export default x",
        ] {
            assert!(matches!(
                parse(src, &mut state, request(1)),
                Err(ParseError::Miss)
            ));
            assert_eq!(state.log.checkpoint(), saved);
        }
        assert_eq!(state.node(item.id).unwrap().span.stop, item.span.stop);
        assert!(matches!(
            parse(b"export as  x", &mut state, request(1)),
            Err(ParseError::SyntaxError { offset: 11 })
        ));
        assert!(matches!(
            parse(b"export as /*", &mut state, request(1)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 12
            }))
        ));
    }

    #[test]
    fn names_use_reference_context_and_cut_at_the_end_of_namespace() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"export as namespace await;";
        assert!(parse(src, &mut state, request(2)).is_ok());
        let mut q = request(2);
        q.context.await_context = true;
        for input in [
            src.as_slice(),
            b"export as namespace #x",
            b"export as namespace 'x'",
        ] {
            assert!(matches!(
                parse(input, &mut state, q),
                Err(ParseError::SyntaxError { offset: 20 })
            ));
        }
        assert!(matches!(
            parse(b"export as namespace   ", &mut state, q),
            Err(ParseError::SyntaxError { offset: 19 })
        ));
    }

    #[test]
    fn automatic_stops_leave_the_next_token_and_its_trivia() {
        let mut state = Parser::empty(Mode::Tsx);
        for src in [
            b"export as namespace X".as_slice(),
            b"export as namespace X /*x*/ }",
            b"export as namespace X /*\n*/ next;",
        ] {
            let saved = state.log.checkpoint();
            let Ok(item) = parse(src, &mut state, request(3)) else {
                panic!("expected automatic termination")
            };
            assert_eq!(item.span.stop, 21);
            assert_eq!(state.log.checkpoint(), saved + 4);
        }
        for (src, depth) in [
            (b"/*".as_slice(), 0),
            (b"export as namespace X;", 1),
            (b"export as namespace X", 2),
        ] {
            assert!(matches!(
                parse(src, &mut state, request(depth)),
                Err(ParseError::Exhausted)
            ));
        }
    }

    #[test]
    fn probes_allow_keyword_escapes_and_an_absent_terminator() {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request(3);
        q.context.type_probe = true;
        for (src, expected) in [
            (br"\u0065xport as namespace X;".as_slice(), 0),
            (br"export \u{61}s namespace X;", 7),
            (br"export as \u006eamespace X;", 10),
            (b"export as namespace X Y;", 22),
        ] {
            assert!(matches!(
                parse(src, &mut state, request(3)),
                Err(ParseError::SyntaxError { offset }) if offset == expected
            ));
            let Ok(item) = parse(src, &mut state, q) else {
                panic!("expected a successful type probe")
            };
            assert_eq!(item.span.stop, if expected == 22 { 21 } else { src.len() });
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
    fn logical_namespace_exports_keep_explicit_and_implicit_terminators_separate() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let q = Request {
                pos: 1,
                ..request(2)
            };
            let src = b"x\n* export\n* as\n* namespace\n* N\n* ;";
            let Ok(item) = super::read_namespace_export_declaration(active(src), &mut state, q)
            else {
                panic!("expected a namespace declaration")
            };
            assert_eq!((item.span.start, item.span.stop), (4, src.len()));
            assert_eq!(state.log.checkpoint(), 5);
            let last = state.log.token(4).unwrap();
            assert!(last.kind == TokenKind::Semicolon);
            assert!(last.preceding_line_break());
            let next = active(b"x\n* export as namespace N\n* next");
            let q = Request { depth: 3, ..q };
            let Ok(implicit) = super::read_namespace_export_declaration(next, &mut state, q) else {
                panic!("expected an automatic stop")
            };
            assert_eq!(implicit.span.stop, 25);
            assert_eq!(state.log.checkpoint(), 9);
        }
    }

    #[test]
    fn logical_export_commits_after_as_and_reports_physical_offsets() {
        let mut state = Parser::empty(Mode::Tsx);
        let q = request(1);
        let read = super::read_namespace_export_declaration;
        assert!(matches!(
            read(active(b"export\n* *"), &mut state, q),
            Err(ParseError::Miss)
        ));
        assert!(matches!(
            read(active(b"export as\n* next"), &mut state, q),
            Err(ParseError::SyntaxError { offset: 12 })
        ));
        assert!(matches!(
            read(active(b"export as\n* /*"), &mut state, q),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 14
            }))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }
}
