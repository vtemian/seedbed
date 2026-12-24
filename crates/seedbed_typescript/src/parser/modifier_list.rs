use alloc::vec::Vec;

use crate::error::ParseError;
use crate::parser::full::{Items, Parsed, Parser, Request};
use crate::parser::modifier::read_modifier;
use crate::parser::reader::{Input, scan};
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};

fn starts_static(src: Input<'_>, pos: usize, mode: Mode) -> bool {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(item) => item.kind == TokenKind::KwStatic,
        Err(_) => false,
    }
}

fn non_static_modifier(
    src: Input<'_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    let next = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if next.kind == TokenKind::KwStatic {
        return Err(ParseError::Miss);
    }
    read_modifier(src, state, request)
}

pub(super) fn modifier_rest(
    src: &[u8],
    state: &mut Parser,
    request: Request,
    items: Items,
) -> Result<Items, ParseError> {
    read_modifier_rest(Input { src, entry: None }, state, request, items)
}

pub(super) fn read_modifier_rest(
    src: Input<'_>,
    state: &mut Parser,
    request: Request,
    mut items: Items,
) -> Result<Items, ParseError> {
    loop {
        let pos = items.span.stop;
        let next = match non_static_modifier(src, state, Request { pos, ..request }) {
            Ok(item) => item,
            Err(ParseError::Miss) => return Ok(items),
            Err(e) => return Err(e),
        };
        items.values.push(next.id);
        items.span.stop = next.span.stop;
    }
}

fn modifier_tail(
    src: Input<'_>,
    state: &mut Parser,
    request: Request,
    mut items: Items,
) -> Result<Items, ParseError> {
    let pos = items.span.stop;
    let next = match read_modifier(src, state, Request { pos, ..request }) {
        Ok(item) => item,
        Err(ParseError::Miss) => return Ok(items),
        Err(e) => return Err(e),
    };
    items.values.push(next.id);
    items.span.stop = next.span.stop;
    read_modifier_rest(src, state, request, items)
}

pub(super) fn read_modifier_list(
    src: Input<'_>,
    state: &mut Parser,
    request: Request,
) -> Result<Items, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let inner = Request {
        depth: request.depth - 1,
        ..request
    };
    let first = read_modifier(src, state, inner)?;
    let mut items = Items {
        span: Span {
            start: request.pos,
            stop: first.span.stop,
        },
        values: Vec::new(),
        trailing_comma: false,
    };
    items.values.push(first.id);
    let items = read_modifier_rest(src, state, inner, items)?;
    if starts_static(src, request.pos, state.mode) {
        Ok(items)
    } else {
        modifier_tail(src, state, inner, items)
    }
}

pub fn parse_modifier_list(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Items, ParseError> {
    read_modifier_list(Input { src, entry: None }, state, request)
}

#[cfg(test)]
mod tests {
    use super::parse_modifier_list;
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
    fn both_chunks_stop_before_a_repeated_static() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b"!  public static\nreadonly /*x*/ static f";
        let mut q = request(2);
        q.pos = 1;
        let Ok(items) = parse_modifier_list(src, &mut state, q) else {
            panic!("expected modifiers around static")
        };
        assert_eq!((items.span.start, items.span.stop), (1, 25));
        assert!(!items.trailing_comma);
        assert_eq!(items.values.len(), 3);
        let kinds = [
            TokenKind::KwPublic,
            TokenKind::KwStatic,
            TokenKind::KwReadonly,
        ];
        for (i, kind) in kinds.into_iter().enumerate() {
            let node = state.node(items.values[i]).unwrap();
            assert!(matches!(node.kind, Kind::Modifier(k) if k == kind));
            assert!(state.log.token(i).unwrap().kind == kind);
        }
        let src = br"static public s\u0074atic f";
        let Ok(items) = parse_modifier_list(src, &mut state, request(2)) else {
            panic!("the repeated static must not be validated")
        };
        assert_eq!(items.span.stop, 13);
        assert_eq!(items.values.len(), 2);
        assert_eq!(state.log.checkpoint(), 5);
    }

    #[test]
    fn a_list_requires_one_modifier_and_keeps_context_through_the_tail() {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request(2);
        q.context.stop_at_static_block = true;
        for src in ["", "x", "public\nx", "static {"] {
            assert!(matches!(
                parse_modifier_list(src.as_bytes(), &mut state, q),
                Err(ParseError::Miss)
            ));
        }
        assert_eq!(state.log.checkpoint(), 0);
        let Ok(items) = parse_modifier_list(b"private static {", &mut state, q) else {
            panic!("expected only private")
        };
        assert_eq!(items.span.stop, 7);
        assert_eq!(state.log.checkpoint(), 1);
        assert!(matches!(
            parse_modifier_list(br"private s\u0074atic f", &mut state, q),
            Err(ParseError::SyntaxError { offset: 8 })
        ));
        assert!(matches!(
            parse_modifier_list(br"static p\u0075blic f", &mut state, q),
            Err(ParseError::SyntaxError { offset: 7 })
        ));
    }

    #[test]
    fn repeated_modifiers_share_one_child_depth() {
        let mut state = Parser::empty(Mode::Ts);
        for depth in [0, 1] {
            assert!(matches!(
                parse_modifier_list(b"/*", &mut state, request(depth)),
                Err(ParseError::Exhausted)
            ));
        }
        assert!(matches!(
            parse_modifier_list(b"/*", &mut state, request(2)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 2
            }))
        ));
        let mut src = b"public ".repeat(96);
        src.extend_from_slice(b"static ");
        src.extend_from_slice(&b"readonly ".repeat(96));
        src.push(b'x');
        let Ok(items) = parse_modifier_list(&src, &mut state, request(2)) else {
            panic!("expected a long modifier list")
        };
        assert_eq!(items.values.len(), 193);
        assert_eq!(items.span.stop, src.len() - 2);
        assert_eq!(state.log.checkpoint(), 193);
    }

    fn active(src: &[u8]) -> super::Input<'_> {
        super::Input {
            src,
            entry: Some(0),
        }
    }

    #[test]
    fn active_chunks_keep_only_one_static() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let mut q = request(2);
            q.pos = 1;
            q.context.stop_at_static_block = true;
            assert!(matches!(
                super::read_modifier_list(active(b"X\n* static\n* {"), &mut state, q),
                Err(ParseError::Miss)
            ));
            let src = b"X\n* public static\n* readonly static f";
            let Ok(items) = super::read_modifier_list(active(src), &mut state, q) else {
                panic!("expected modifiers around static")
            };
            assert_eq!((items.span.start, items.span.stop), (1, 28));
            assert_eq!(items.values.len(), 3);
            assert_eq!(state.log.checkpoint(), 3);
            assert!(state.log.token(1).unwrap().kind == TokenKind::KwStatic);
            assert!(state.log.token(2).unwrap().preceding_line_break());
            let mut shallow = request(1);
            shallow.pos = 1;
            assert!(matches!(
                super::read_modifier_list(active(src), &mut state, shallow),
                Err(ParseError::Exhausted)
            ));
            assert_eq!(state.log.checkpoint(), 3);
        }
    }
}
