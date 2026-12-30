use crate::error::{ParseError, cut};
use crate::name_role::NameRole;
use crate::parser::full::{Context, ImportPhase, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::named_list::{read_named_comma, read_named_exports, read_named_imports};
use crate::parser::namespace_word::{read_namespace_export, read_namespace_import};
use crate::parser::primary::{permits_reference, read_identifier_reference};
use crate::parser::reader::{Input, scan};
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};

pub(super) fn read_named_bindings(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let inner = Request {
        depth: request.depth - 1,
        ..request
    };
    match read_namespace_import(src, state, inner) {
        Err(ParseError::Miss) => read_named_imports(src, state, inner),
        result => result,
    }
}

pub(super) fn read_export_clause(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let inner = Request {
        depth: request.depth - 1,
        ..request
    };
    match read_named_exports(src, state, inner) {
        Err(ParseError::Miss) => read_namespace_export(src, state, inner),
        result => result,
    }
}

fn type_ahead(src: Input<'_, '_>, pos: usize, mode: Mode, context: Context) -> bool {
    let Ok(next) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    if next.kind == TokenKind::KwFrom {
        let Ok(after) = scan(src, next.span.stop, Goal::Normal, mode) else {
            return false;
        };
        return after.kind == TokenKind::KwFrom || after.kind == TokenKind::Equal;
    }
    (NameRole::Ordinary.accepts(next.kind) && permits_reference(context, next.kind))
        || next.kind == TokenKind::Star
        || next.kind == TokenKind::LeftBrace
}

fn defer_ahead(src: Input<'_, '_>, pos: usize, mode: Mode) -> bool {
    let Ok(next) = scan(src, pos, Goal::Normal, mode) else {
        return true;
    };
    if next.kind == TokenKind::KwFrom {
        let Ok(after) = scan(src, next.span.stop, Goal::Normal, mode) else {
            return true;
        };
        return after.kind != TokenKind::StringLiteral;
    }
    next.kind != TokenKind::Comma && next.kind != TokenKind::Equal
}

pub(super) fn read_import_phase(
    src: Input<'_, '_>,
    mode: Mode,
    context: Context,
    first: &Token,
) -> ImportPhase {
    if first.kind == TokenKind::KwType && type_ahead(src, first.span.stop, mode, context) {
        return ImportPhase::TypeOnly;
    }
    if first.kind == TokenKind::KwDefer && defer_ahead(src, first.span.stop, mode) {
        return ImportPhase::Deferred;
    }
    ImportPhase::Ordinary
}

fn default_tail(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<(Option<NodeId>, usize), ParseError> {
    let pos = match read_named_comma(src, state, request.pos) {
        Ok(pos) => pos,
        Err(ParseError::Miss) => return Ok((None, request.pos)),
        Err(e) => return Err(e),
    };
    let next = cut(
        read_named_bindings(src, state, Request { pos, ..request }),
        pos,
    )?;
    Ok((Some(next.id), next.span.stop))
}

struct Bindings {
    name: Option<NodeId>,
    named: Option<NodeId>,
    stop: usize,
}

fn import_bindings(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Bindings, ParseError> {
    match read_identifier_reference(src, state, request) {
        Ok(name) => {
            let tail = Request {
                pos: name.span.stop,
                ..request
            };
            let (named, stop) = default_tail(src, state, tail)?;
            Ok(Bindings {
                name: Some(name.id),
                named,
                stop,
            })
        }
        Err(ParseError::Miss) => {
            let bindings = read_named_bindings(src, state, request)?;
            Ok(Bindings {
                name: None,
                named: Some(bindings.id),
                stop: bindings.span.stop,
            })
        }
        Err(e) => Err(e),
    }
}

fn clause_finish(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    start: usize,
    phase: ImportPhase,
) -> Result<Parsed, ParseError> {
    let bindings = import_bindings(src, state, request)?;
    state.push(Node {
        span: Span {
            start,
            stop: bindings.stop,
        },
        context: request.context,
        kind: Kind::ImportClause {
            phase,
            name: bindings.name,
            named_bindings: bindings.named,
        },
    })
}

fn clause_body(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    first: Token,
    phase: ImportPhase,
) -> Result<Parsed, ParseError> {
    let start = first.span.start;
    if matches!(phase, ImportPhase::Ordinary) {
        return clause_finish(src, state, request, start, phase);
    }
    let inner = Request {
        pos: first.span.stop,
        ..request
    };
    let saved = state.log.checkpoint();
    state.log.push(first)?;
    let result = clause_finish(src, state, inner, start, phase);
    if matches!(result, Err(ParseError::Miss)) {
        state.log.rewind(saved);
    }
    result
}

pub(super) fn read_import_clause(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let first = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    let phase = read_import_phase(src, state.mode, request.context, &first);
    let inner = Request {
        depth: request.depth - 1,
        ..request
    };
    clause_body(src, state, inner, first, phase)
}

pub fn parse_named_bindings(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_named_bindings(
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

pub fn parse_export_clause(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_export_clause(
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

pub fn parse_import_clause(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_import_clause(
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
    use super::{parse_export_clause, parse_import_clause, parse_named_bindings};
    use crate::full::{Context, ImportPhase, Kind, Parser, Request};
    use crate::{LexError, Mode, ParseError};

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    fn assert_active_clause(mode: Mode, src: &str, count: usize, stop: usize) {
        let mut state = Parser::empty(mode);
        let mut q = request(8);
        q.pos = 1;
        let input = super::Input {
            src: src.as_bytes(),
            entry: Some(0),
            ahead: None,
            javascript: None,
        };
        let Ok(item) = super::read_import_clause(input, &mut state, q) else {
            panic!("expected an import clause for {src}")
        };
        assert_eq!((item.span.start, item.span.stop), (4, stop));
        assert_eq!(state.log.checkpoint(), count);
        for i in 0..count {
            assert!(state.log.token(i).unwrap().preceding_line_break());
        }
    }

    #[test]
    fn active_clause_lookahead_and_bindings_share_the_reader() {
        for mode in [Mode::Ts, Mode::Tsx] {
            for (src, count, stop) in [
                ("X\n* type\n* from\n* 'm'", 1, 8),
                ("X\n* type\n* from\n* from", 2, 15),
                ("X\n* defer\n* *\n* as\n* ns", 4, 23),
                ("X\n* x\n* ,\n* {\n* a\n* }", 5, 21),
            ] {
                assert_active_clause(mode, src, count, stop);
            }
        }
    }

    #[test]
    fn a_phase_word_can_instead_be_the_default_name() {
        let mut state = Parser::empty(Mode::Ts);
        for (src, expected, start, stop) in [
            ("type from 'm'", None, 0, 4),
            ("type from from 'm'", Some("type"), 5, 9),
            ("type from = A", Some("type"), 5, 9),
            (r"t\u0079pe X", Some("type"), 10, 11),
            ("defer from 'm'", None, 0, 5),
            ("defer from from 'm'", Some("defer"), 6, 10),
            ("defer = A", None, 0, 5),
        ] {
            let at = state.log.checkpoint();
            let Ok(item) = parse_import_clause(src.as_bytes(), &mut state, request(2)) else {
                panic!("expected an import clause for {src}")
            };
            let Kind::ImportClause {
                phase,
                name: Some(id),
                named_bindings: None,
            } = state.node(item.id).unwrap().kind
            else {
                panic!("expected a default import")
            };
            let word = match phase {
                ImportPhase::Ordinary => None,
                ImportPhase::TypeOnly => Some("type"),
                ImportPhase::Deferred => Some("defer"),
            };
            assert_eq!(word, expected);
            assert_eq!(state.node(id).unwrap().span.start, start);
            assert_eq!(item.span.stop, stop);
            assert_eq!(state.log.checkpoint(), at + 1 + usize::from(word.is_some()));
        }
    }

    #[test]
    fn a_comma_requires_named_bindings_at_the_same_child_depth() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b"  defer, {x}";
        let Ok(item) = parse_import_clause(src, &mut state, request(7)) else {
            panic!("expected both the default and named imports")
        };
        let Kind::ImportClause {
            phase: ImportPhase::Ordinary,
            name: Some(id),
            named_bindings: Some(group),
        } = state.node(item.id).unwrap().kind
        else {
            panic!("expected defer as a name")
        };
        assert_eq!((item.span.start, item.span.stop), (2, src.len()));
        assert_eq!(state.node(id).unwrap().span.stop, 7);
        assert!(matches!(
            state.node(group).unwrap().kind,
            Kind::NamedImports(_)
        ));
        assert!(matches!(
            parse_import_clause(src, &mut state, request(6)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_import_clause(b"F,   X", &mut state, request(7)),
            Err(ParseError::SyntaxError { offset: 2 })
        ));
    }

    #[test]
    fn speculative_phase_lookahead_and_rollback_preserve_the_live_prefix() {
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(7);
        q.context.await_context = true;
        let Ok(item) = parse_import_clause(b"type await", &mut state, q) else {
            panic!("expected type as a name in an await context")
        };
        assert_eq!(item.span.stop, 4);
        for src in [b"defer 'm'".as_slice(), b"defer", b"'m'"] {
            assert!(matches!(
                parse_import_clause(src, &mut state, q),
                Err(ParseError::Miss)
            ));
            assert_eq!(state.log.checkpoint(), 1);
        }
        assert!(matches!(
            parse_import_clause(b"type /*", &mut state, q),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 7
            }))
        ));
    }

    #[test]
    fn star_with_no_alias_commits_only_for_imports() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_export_clause(b"* from 'm'", &mut state, request(6)),
            Err(ParseError::Miss)
        ));
        assert_eq!(state.log.checkpoint(), 0);
        assert!(matches!(
            parse_named_bindings(b"* from 'm'", &mut state, request(6)),
            Err(ParseError::SyntaxError { offset: 2 })
        ));
        assert!(parse_export_clause(b"* as 'x'", &mut state, request(6)).is_ok());
    }

    #[test]
    fn deferred_namespace_starts_on_a_new_line() {
        let mut state = Parser::empty(Mode::Ts);
        let Ok(item) = parse_import_clause(b"defer\n* as ns", &mut state, request(4)) else {
            panic!("expected a deferred namespace")
        };
        assert!(matches!(
            state.node(item.id).unwrap().kind,
            Kind::ImportClause {
                phase: ImportPhase::Deferred,
                name: None,
                named_bindings: Some(_)
            }
        ));
    }
}
