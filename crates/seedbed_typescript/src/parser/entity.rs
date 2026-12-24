use crate::error::ParseError;
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::keyword_head::parse_identifier_or_keyword;
use crate::parser::qualified::parse_qualified_name;
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

pub(super) fn qualify(
    state: &mut Parser,
    context: Context,
    left: Parsed,
    right: Parsed,
) -> Result<Parsed, ParseError> {
    state.push(Node {
        span: Span {
            start: left.span.start,
            stop: right.span.stop,
        },
        context,
        kind: Kind::QualifiedName {
            left: left.id,
            right: right.id,
        },
    })
}

pub(super) fn finish_entity(
    src: &[u8],
    state: &mut Parser,
    head: Parsed,
) -> Result<(Parsed, usize), ParseError> {
    let item = match scan(src, head.span.stop, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::Dot {
        let stop = item.span.stop;
        state.log.push(item)?;
        Ok((head, stop))
    } else {
        Ok((head, head.span.stop))
    }
}

fn entity_rest(
    src: &[u8],
    state: &mut Parser,
    request: Request,
    mut head: Parsed,
) -> Result<(Parsed, usize), ParseError> {
    loop {
        let inner = Request {
            pos: head.span.stop,
            ..request
        };
        let right = match parse_qualified_name(src, state, inner) {
            Ok(name) => name,
            Err(ParseError::Miss) => return finish_entity(src, state, head),
            Err(e) => return Err(e),
        };
        head = qualify(state, request.context, head, right)?;
    }
}

pub fn parse_entity_name(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<(Parsed, usize), ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let inner = Request {
        depth: request.depth - 1,
        ..request
    };
    let head = parse_identifier_or_keyword(src, state, inner)?;
    entity_rest(src, state, inner, head)
}

#[cfg(test)]
mod tests {
    use super::parse_entity_name;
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
    fn qualification_folds_left_and_preserves_keyword_spans() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"  number . class.X<T>";
        let Ok((head, stop)) = parse_entity_name(src, &mut state, request(4)) else {
            panic!("expected a qualified name")
        };
        assert_eq!((head.span.start, head.span.stop, stop), (2, 18, 18));
        let Kind::QualifiedName { left, right } = state.node(head.id).unwrap().kind else {
            panic!("expected the outer name")
        };
        assert_eq!(state.node(right).unwrap().span.start, 17);
        let inner = state.node(left).unwrap();
        assert_eq!((inner.span.start, inner.span.stop), (2, 16));
        let Kind::QualifiedName { left, right } = inner.kind else {
            panic!("expected the inner name")
        };
        for (id, start) in [(left, 2), (right, 11)] {
            let item = state.node(id).unwrap();
            assert!(matches!(item.kind, Kind::Identifier));
            assert_eq!(item.span.start, start);
        }
        assert_eq!(state.log.checkpoint(), 5);
    }

    #[test]
    fn a_type_argument_dot_advances_only_the_cursor() {
        let mut state = Parser::empty(Mode::Tsx);
        for (src, end, stop, count) in [
            ("A.<T>", 1, 2, 2),
            ("A.B /*x*/ . /*y*/ <T>", 3, 11, 4),
            ("A.\n<T>", 1, 2, 2),
        ] {
            let start = state.log.checkpoint();
            let Ok((item, next)) = parse_entity_name(src.as_bytes(), &mut state, request(4)) else {
                panic!("expected a name followed by a type argument dot")
            };
            assert_eq!((item.span.stop, next), (end, stop));
            assert_eq!(state.log.checkpoint(), start + count);
            let dot = state.log.token(start + count - 1).unwrap();
            assert!(matches!(dot.kind, TokenKind::Dot));
            assert_eq!(dot.span.stop, stop);
        }
        for src in ["A.5", "A...", "A <T>"] {
            let start = state.log.checkpoint();
            let Ok((_, stop)) = parse_entity_name(src.as_bytes(), &mut state, request(3)) else {
                panic!("expected a bare identifier")
            };
            assert_eq!(stop, 1);
            assert_eq!(state.log.checkpoint(), start + 1);
        }
    }

    #[test]
    fn qualification_depth_is_independent_of_chain_length() {
        let mut state = Parser::empty(Mode::Ts);
        let mut src = b"A".to_vec();
        src.extend_from_slice(&b".x".repeat(128));
        let Ok((head, stop)) = parse_entity_name(&src, &mut state, request(4)) else {
            panic!("expected a long qualified name")
        };
        assert_eq!((head.span.stop, stop), (src.len(), src.len()));
        assert_eq!(state.log.checkpoint(), 257);
        assert!(matches!(
            parse_entity_name(&src, &mut state, request(3)),
            Err(ParseError::Exhausted)
        ));
    }

    #[test]
    fn a_missing_head_preserves_the_trace_and_a_dot_commits() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_entity_name(b"0", &mut state, request(2)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_entity_name(b"0", &mut state, request(3)),
            Err(ParseError::Miss)
        ));
        assert_eq!(state.log.checkpoint(), 0);
        for (src, expected) in [("A.", 2), ("A.<<", 2), ("A.#x", 4), ("A.\nx y", 2)] {
            assert!(matches!(
                parse_entity_name(src.as_bytes(), &mut state, request(4)),
                Err(ParseError::SyntaxError { offset }) if offset == expected
            ));
        }
        for src in ["A /*", "A./*"] {
            assert!(matches!(
                parse_entity_name(src.as_bytes(), &mut state, request(4)),
                Err(ParseError::Lexical(LexError::UnterminatedComment {
                    offset: 4
                }))
            ));
        }
    }

    #[test]
    fn a_probe_can_qualify_an_empty_name_after_a_consumed_dot() {
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(4);
        q.context.type_probe = true;
        let Ok((head, stop)) = parse_entity_name(b"A. .#x", &mut state, q) else {
            panic!("expected a probe name")
        };
        assert_eq!(stop, 6);
        let Kind::QualifiedName { left, right } = state.node(head.id).unwrap().kind else {
            panic!("expected the outer name")
        };
        assert!(matches!(
            state.node(right).unwrap().kind,
            Kind::PrivateIdentifier
        ));
        let Kind::QualifiedName { right, .. } = state.node(left).unwrap().kind else {
            panic!("expected the inner name")
        };
        let missing = state.node(right).unwrap();
        assert!(matches!(missing.kind, Kind::Identifier));
        assert_eq!((missing.span.start, missing.span.stop), (2, 2));
        assert_eq!(state.log.checkpoint(), 4);
    }
}
