use alloc::vec::Vec;

use crate::error::ParseError;
use crate::parser::full::{Context, Items, Kind, Node, Parsed, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::specifier::{read_export_specifier, read_import_specifier};
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};

fn from_string(src: Input<'_, '_>, pos: usize, mode: Mode) -> bool {
    let Ok(first) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    if first.kind != TokenKind::KwFrom {
        return false;
    }
    let Ok(second) = scan(src, first.span.stop, Goal::Normal, mode) else {
        return false;
    };
    second.kind == TokenKind::StringLiteral
}

fn named_entry(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    importing: bool,
) -> Result<Parsed, ParseError> {
    if from_string(src, request.pos, state.mode) {
        return Err(ParseError::Miss);
    }
    if importing {
        read_import_specifier(src, state, request)
    } else {
        read_export_specifier(src, state, request)
    }
}

pub(super) fn read_named_comma(
    src: Input<'_, '_>,
    state: &mut Parser,
    pos: usize,
) -> Result<usize, ParseError> {
    let comma = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if comma.kind != TokenKind::Comma {
        return Err(ParseError::Miss);
    }
    let stop = comma.span.stop;
    state.log.push(comma)?;
    Ok(stop)
}

fn named_rest(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    importing: bool,
    mut items: Items,
) -> Result<Items, ParseError> {
    loop {
        let pos = match read_named_comma(src, state, items.span.stop) {
            Ok(pos) => pos,
            Err(ParseError::Miss) => return Ok(items),
            Err(e) => return Err(e),
        };
        let next = match named_entry(src, state, Request { pos, ..request }, importing) {
            Ok(item) => item,
            Err(ParseError::Miss) => {
                items.span.stop = pos;
                items.trailing_comma = true;
                return Ok(items);
            }
            Err(e) => return Err(e),
        };
        items.values.push(next.id);
        items.span.stop = next.span.stop;
    }
}

fn named_items(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    importing: bool,
) -> Result<Items, ParseError> {
    let mut items = Items {
        span: Span {
            start: request.pos,
            stop: request.pos,
        },
        values: Vec::new(),
        trailing_comma: false,
    };
    let first = match named_entry(src, state, request, importing) {
        Ok(item) => item,
        Err(ParseError::Miss) => return Ok(items),
        Err(e) => return Err(e),
    };
    items.values.push(first.id);
    items.span.stop = first.span.stop;
    named_rest(src, state, request, importing, items)
}

fn finish_list(
    src: Input<'_, '_>,
    state: &mut Parser,
    context: Context,
    importing: bool,
    group: (usize, Items),
) -> Result<Parsed, ParseError> {
    let (start, items) = group;
    let right = match scan(src, items.span.stop, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if right.kind != TokenKind::RightBrace {
        return Err(ParseError::SyntaxError {
            offset: right.span.start,
        });
    }
    let stop = right.span.stop;
    state.log.push(right)?;
    let kind = if importing {
        Kind::NamedImports(items)
    } else {
        Kind::NamedExports(items)
    };
    state.push(Node {
        span: Span { start, stop },
        context,
        kind,
    })
}

fn named_list(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    importing: bool,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let left = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if left.kind != TokenKind::LeftBrace {
        return Err(ParseError::Miss);
    }
    let start = left.span.start;
    let inner = Request {
        pos: left.span.stop,
        depth: request.depth - 1,
        ..request
    };
    state.log.push(left)?;
    let items = named_items(src, state, inner, importing)?;
    finish_list(src, state, request.context, importing, (start, items))
}

pub(super) fn read_named_imports(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    named_list(src, state, request, true)
}

pub(super) fn read_named_exports(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    named_list(src, state, request, false)
}

pub fn parse_named_imports(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_named_imports(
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

pub fn parse_named_exports(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_named_exports(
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
    use super::{parse_named_exports as exports, parse_named_imports as imports};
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
    fn list_span_ends_after_a_trailing_comma_and_before_closing_trivia() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"  {'a' as b, type C, /*x*/ }!";
        let Ok(parsed) = imports(src, &mut state, request(5)) else {
            panic!("expected named imports")
        };
        let Kind::NamedImports(items) = &state.node(parsed.id).unwrap().kind else {
            panic!("expected an import list")
        };
        assert_eq!((parsed.span.start, parsed.span.stop), (2, src.len() - 1));
        assert_eq!((items.span.start, items.span.stop), (3, 20));
        assert!(items.trailing_comma);
        assert_eq!(items.values.len(), 2);
        let first = state.node(items.values[0]).unwrap();
        let second = state.node(items.values[1]).unwrap();
        assert_eq!((first.span.start, first.span.stop), (3, 11));
        assert_eq!((second.span.start, second.span.stop), (13, 19));
        assert!(matches!(
            second.kind,
            Kind::ImportSpecifier {
                is_type_only: true,
                ..
            }
        ));
        assert_eq!(state.log.checkpoint(), 9);
        assert!(matches!(state.log.token(7).unwrap().kind, TokenKind::Comma));
        assert!(matches!(
            state.log.token(8).unwrap().kind,
            TokenKind::RightBrace
        ));
    }

    #[test]
    fn empty_items_and_many_entries_use_one_depth_budget() {
        let mut state = Parser::empty(Mode::Tsx);
        let Ok(empty) = exports(b"  { /*x*/ }", &mut state, request(5)) else {
            panic!("expected empty exports")
        };
        let Kind::NamedExports(xs) = &state.node(empty.id).unwrap().kind else {
            panic!("expected an export list")
        };
        assert!(xs.values.is_empty() && !xs.trailing_comma);
        assert_eq!((xs.span.start, xs.span.stop), (3, 3));
        assert_eq!(state.log.checkpoint(), 2);
        let mut src = b"{".to_vec();
        src.extend_from_slice(&b"x,".repeat(96));
        src.extend_from_slice(b"from }");
        let Ok(many) = exports(&src, &mut state, request(5)) else {
            panic!("expected a long export list")
        };
        let Kind::NamedExports(xs) = &state.node(many.id).unwrap().kind else {
            panic!("expected an export list")
        };
        assert_eq!(xs.values.len(), 97);
        assert!(!xs.trailing_comma);
        assert_eq!(xs.span.stop, src.len() - 2);
        assert!(matches!(
            exports(&src, &mut state, request(4)),
            Err(ParseError::Exhausted)
        ));
    }

    #[test]
    fn from_before_a_string_stops_the_list_before_entering_a_specifier() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            imports(b"{from 'x'}", &mut state, request(1)),
            Err(ParseError::SyntaxError { offset: 1 })
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert!(matches!(
            exports(b"{x, from 'x'}", &mut state, request(5)),
            Err(ParseError::SyntaxError { offset: 4 })
        ));
        assert!(matches!(
            imports(b"{from /*", &mut state, request(5)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 8
            }))
        ));
        assert!(imports(b"{from as local}", &mut state, request(5)).is_ok());
    }

    #[test]
    fn only_a_missing_opening_brace_can_decline_the_list() {
        let mut state = Parser::empty(Mode::Tsx);
        assert!(matches!(
            imports(b"X", &mut state, request(1)),
            Err(ParseError::Miss)
        ));
        assert_eq!(state.log.checkpoint(), 0);
        for (src, expected) in [("{,}", 1), ("{x,,}", 3), ("{x y}", 3), ("{x,  ", 5)] {
            assert!(matches!(
                exports(src.as_bytes(), &mut state, request(5)),
                Err(ParseError::SyntaxError { offset }) if offset == expected
            ));
        }
        let mut q = request(5);
        q.context.await_context = true;
        assert!(matches!(
            imports(b"{x, await}", &mut state, q),
            Err(ParseError::SyntaxError { offset: 4 })
        ));
        assert!(exports(b"{x, await}", &mut state, q).is_ok());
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
    fn active_named_lists_keep_only_committed_commas_and_closing_braces() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let mut q = request(5);
            q.pos = 1;
            let src = b"X\n* {\n* 'a' as b\n* ,\n* type C,\n* }!";
            let Ok(parsed) = super::read_named_imports(active(src), &mut state, q) else {
                panic!("expected named imports")
            };
            let Kind::NamedImports(items) = &state.node(parsed.id).unwrap().kind else {
                panic!("expected import items")
            };
            assert_eq!((parsed.span.start, parsed.span.stop), (4, src.len() - 1));
            assert_eq!((items.span.start, items.span.stop), (5, 30));
            assert!(items.trailing_comma);
            assert_eq!(items.values.len(), 2);
            assert_eq!(state.log.checkpoint(), 9);
            let comma = state.log.token(4).unwrap();
            assert!(comma.kind == TokenKind::Comma);
            assert!(comma.preceding_line_break());
            assert!(state.log.token(8).unwrap().preceding_line_break());
            let Ok(empty) = super::read_named_exports(active(b"X\n* {\n* }"), &mut state, q) else {
                panic!("expected empty exports")
            };
            let Kind::NamedExports(items) = &state.node(empty.id).unwrap().kind else {
                panic!("expected export items")
            };
            assert_eq!((items.span.start, items.span.stop), (5, 5));
            assert!(items.values.is_empty());
            assert!(!items.trailing_comma);
            assert_eq!(state.log.checkpoint(), 11);
        }
    }

    #[test]
    fn active_from_string_rejection_precedes_specifier_depth() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let mut q = request(1);
            q.pos = 1;
            assert!(matches!(
                super::read_named_imports(active(b"X\n* {\n* from\n* 'pkg' }"), &mut state, q),
                Err(ParseError::SyntaxError { offset: 8 })
            ));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(matches!(
                super::read_named_exports(active(b"X\n* {\n* from as x }"), &mut state, q),
                Err(ParseError::Exhausted)
            ));
            assert_eq!(state.log.checkpoint(), 2);
            q.depth = 5;
            let bad = b"X\n* { x,\n* /*";
            assert!(matches!(
                super::read_named_exports(active(bad), &mut state, q),
                Err(ParseError::Lexical(LexError::UnterminatedComment { offset })) if offset == bad.len()
            ));
        }
    }
}
