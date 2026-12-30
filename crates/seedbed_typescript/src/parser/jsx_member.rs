use crate::error::{ParseError, cut};
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::jsx_word::{jsx_identifier, read_jsx_namespaced_name};
use crate::parser::named::{property_word, read_property_access};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};

fn member_dot(src: Input<'_, '_>, pos: usize, mode: Mode) -> Result<Token, ParseError> {
    let item = match scan(src, pos, Goal::Normal, mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::Dot {
        Ok(item)
    } else {
        Err(ParseError::Miss)
    }
}

fn member_name(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    let item = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if item.flags.fixed || item.flags.braced || !property_word(item.kind) {
        return Err(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    let name = cut(read_property_access(src, state, request), request.pos)?;
    if item.kind == TokenKind::PrivateIdentifier {
        return Err(ParseError::SyntaxError {
            offset: name.span.stop,
        });
    }
    Ok(name)
}

fn record_base(state: &mut Parser, context: Context, first: Token) -> Result<Parsed, ParseError> {
    let kind = if first.kind == TokenKind::KwThis {
        Kind::ThisKeyword
    } else {
        Kind::Identifier
    };
    record(state, context, first, kind)
}

fn member_step(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    head: Parsed,
    dot: Token,
) -> Result<Parsed, ParseError> {
    let pos = dot.span.stop;
    state.log.push(dot)?;
    let name = member_name(src, state, Request { pos, ..request })?;
    state.push(Node {
        span: Span {
            start: head.span.start,
            stop: name.span.stop,
        },
        context: request.context,
        kind: Kind::PropertyAccessExpression {
            expression: head.id,
            name: name.id,
        },
    })
}

fn member_rest(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    mut head: Parsed,
) -> Result<Parsed, ParseError> {
    loop {
        let dot = match member_dot(src, head.span.stop, state.mode) {
            Ok(dot) => dot,
            Err(ParseError::Miss) => return Ok(head),
            Err(e) => return Err(e),
        };
        head = member_step(src, state, request, head, dot)?;
    }
}

pub(super) fn read_jsx_member_name(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    if matches!(state.mode, Mode::Ts) {
        return Err(ParseError::Miss);
    }
    let first = jsx_identifier(src, request.pos, state.mode, false)?;
    let dot = member_dot(src, first.span.stop, state.mode)?;
    let inner = Request {
        depth: request.depth - 1,
        ..request
    };
    let base = record_base(state, request.context, first)?;
    let head = member_step(src, state, inner, base, dot)?;
    member_rest(src, state, inner, head)
}

fn tag_base(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    let first = jsx_identifier(src, request.pos, state.mode, false)?;
    record_base(state, request.context, first)
}

pub(super) fn read_jsx_tag_name(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    if matches!(state.mode, Mode::Ts) {
        return Err(ParseError::Miss);
    }
    let inner = Request {
        depth: request.depth - 1,
        ..request
    };
    match read_jsx_namespaced_name(src, state, inner) {
        Err(ParseError::Miss) => {}
        result => return result,
    }
    match read_jsx_member_name(src, state, inner) {
        Err(ParseError::Miss) => tag_base(src, state, request),
        result => result,
    }
}

fn finish_closing(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    start: usize,
    name: Parsed,
) -> Result<Parsed, ParseError> {
    let right = match scan(src, name.span.stop, Goal::JsxTag, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if right.kind != TokenKind::Greater {
        return Err(ParseError::SyntaxError {
            offset: right.span.start,
        });
    }
    let stop = right.span.stop;
    state.log.push(right)?;
    state.push(Node {
        span: Span { start, stop },
        context: request.context,
        kind: Kind::JsxClosingElement(name.id),
    })
}

pub(super) fn read_jsx_closing_element(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    if matches!(state.mode, Mode::Ts) {
        return Err(ParseError::Miss);
    }
    let left = match scan(src, request.pos, Goal::JsxChild, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if left.kind != TokenKind::LessSlash {
        return Err(ParseError::Miss);
    }
    let start = left.span.start;
    let inner = Request {
        pos: left.span.stop,
        depth: request.depth - 1,
        ..request
    };
    state.log.push(left)?;
    let name = cut(read_jsx_tag_name(src, state, inner), inner.pos)?;
    finish_closing(src, state, request, start, name)
}

pub fn parse_jsx_member_name(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_jsx_member_name(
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

pub fn parse_jsx_tag_name(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_jsx_tag_name(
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

pub fn parse_jsx_closing_element(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_jsx_closing_element(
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
    use super::{parse_jsx_closing_element, parse_jsx_member_name, parse_jsx_tag_name};
    use crate::full::{Context, Kind, Parser, Request};
    use crate::{Goal, LexError, Mode, ParseError};

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn member_chain_folds_left_and_only_the_base_can_be_this() {
        let mut state = Parser::empty(Mode::Tsx);
        let Ok(item) = parse_jsx_member_name(b" this . A.this>", &mut state, request(3)) else {
            panic!("expected a member name")
        };
        let Kind::PropertyAccessExpression { expression, name } = state.node(item.id).unwrap().kind
        else {
            panic!("expected the outer access")
        };
        assert_eq!((item.span.start, item.span.stop), (1, 14));
        assert!(matches!(state.node(name).unwrap().kind, Kind::Identifier));
        let inner = state.node(expression).unwrap();
        let Kind::PropertyAccessExpression { expression, name } = inner.kind else {
            panic!("expected the inner access")
        };
        assert_eq!((inner.span.start, inner.span.stop), (1, 9));
        assert_eq!(state.node(name).unwrap().span.start, 8);
        assert!(matches!(
            state.node(expression).unwrap().kind,
            Kind::ThisKeyword
        ));
        assert_eq!(state.log.checkpoint(), 5);
        assert!(matches!(state.log.token(0).unwrap().goal, Goal::JsxTag));
        for i in 1..5 {
            assert!(matches!(state.log.token(i).unwrap().goal, Goal::Normal));
        }
    }

    #[test]
    fn repeated_dots_reuse_the_same_child_depth() {
        let mut state = Parser::empty(Mode::Tsx);
        let mut src = b"my-tag".to_vec();
        src.extend_from_slice(&b".x".repeat(96));
        let Ok(item) = parse_jsx_member_name(&src, &mut state, request(3)) else {
            panic!("expected a long member chain")
        };
        assert_eq!(item.span.stop, src.len());
        assert_eq!(state.log.checkpoint(), 193);
        assert!(matches!(
            parse_jsx_member_name(b"A.x", &mut state, request(2)),
            Err(ParseError::Exhausted)
        ));
    }

    #[test]
    fn absent_dots_leave_the_base_available_for_other_tag_names() {
        let mut state = Parser::empty(Mode::Tsx);
        for src in [b"this>".as_slice(), b"my-tag>", b"x:y>", b"A...", b"A.5"] {
            assert!(matches!(
                parse_jsx_member_name(src, &mut state, request(1)),
                Err(ParseError::Miss)
            ));
            assert_eq!(state.log.checkpoint(), 0);
        }
        let Ok(simple) = parse_jsx_tag_name(b"my-tag>", &mut state, request(2)) else {
            panic!("expected a simple tag")
        };
        assert!(matches!(
            state.node(simple.id).unwrap().kind,
            Kind::Identifier
        ));
        assert_eq!(simple.span.stop, 6);
        let Ok(pair) = parse_jsx_tag_name(b"this:my-tag>", &mut state, request(2)) else {
            panic!("expected a namespaced tag")
        };
        let Kind::JsxNamespacedName { namespace, .. } = state.node(pair.id).unwrap().kind else {
            panic!("expected a namespaced name")
        };
        assert!(matches!(
            state.node(namespace).unwrap().kind,
            Kind::Identifier
        ));
        assert_eq!(state.log.checkpoint(), 4);
    }

    #[test]
    fn a_dot_commits_to_an_unescaped_public_property() {
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(4);
        q.context.type_probe = true;
        for (src, expected) in [
            (br"A.\u0078".as_slice(), 2),
            (br"A.\u{78}", 2),
            (b"A.#x", 4),
            (b"A.\n#x other", 2),
            (b"A.B.", 4),
            (b"A.  1", 4),
        ] {
            assert!(matches!(
                parse_jsx_tag_name(src, &mut state, q),
                Err(ParseError::SyntaxError { offset }) if offset == expected
            ));
        }
        assert!(matches!(
            parse_jsx_member_name(b"A. >", &mut state, request(1)),
            Err(ParseError::SyntaxError { offset: 3 })
        ));
        assert!(matches!(
            parse_jsx_member_name(b"A.B /*", &mut state, request(3)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 6
            }))
        ));
    }

    #[test]
    fn closing_tags_read_the_child_delimiter_and_a_single_right_angle() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b"</this.A>>";
        let Ok(item) = parse_jsx_closing_element(src, &mut state, request(5)) else {
            panic!("expected a closing tag")
        };
        let Kind::JsxClosingElement(id) = state.node(item.id).unwrap().kind else {
            panic!("expected a closing element")
        };
        let name = state.node(id).unwrap();
        assert_eq!((item.span.start, item.span.stop), (0, 9));
        assert_eq!((name.span.start, name.span.stop), (2, 8));
        assert_eq!(state.log.checkpoint(), 5);
        assert!(matches!(state.log.token(0).unwrap().goal, Goal::JsxChild));
        assert!(matches!(state.log.token(4).unwrap().goal, Goal::JsxTag));
        assert!(matches!(
            parse_jsx_closing_element(src, &mut state, request(4)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_jsx_closing_element(b"</  >", &mut state, request(3)),
            Err(ParseError::SyntaxError { offset: 2 })
        ));
        assert!(matches!(
            parse_jsx_closing_element(b"</A  x>", &mut state, request(3)),
            Err(ParseError::SyntaxError { offset: 5 })
        ));
    }

    #[test]
    fn plain_typescript_declines_before_scanning_but_after_depth() {
        let mut state = Parser::empty(Mode::Ts);
        for parse in [
            parse_jsx_member_name,
            parse_jsx_tag_name,
            parse_jsx_closing_element,
        ] {
            assert!(matches!(
                parse(b"/*", &mut state, request(0)),
                Err(ParseError::Exhausted)
            ));
            assert!(matches!(
                parse(b"/*", &mut state, request(1)),
                Err(ParseError::Miss)
            ));
        }
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn logical_closing_element_preserves_reader_through_property_access() {
        let src = super::Input {
            src: b"T</A\n* .\n* B\n* >==",
            entry: Some(0),
            ahead: None,
            javascript: None,
        };
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(5);
        q.pos = 1;
        let Ok(item) = super::read_jsx_closing_element(src, &mut state, q) else {
            panic!("expected logical JSX tokens")
        };
        assert_eq!((item.span.start, item.span.stop), (1, 16));
        assert_eq!(state.log.checkpoint(), 5);
        assert!(matches!(state.log.token(0).unwrap().goal, Goal::JsxChild));
        assert!(matches!(state.log.token(1).unwrap().goal, Goal::JsxTag));
        assert!(matches!(state.log.token(2).unwrap().goal, Goal::Normal));
        assert!(matches!(state.log.token(3).unwrap().goal, Goal::Normal));
        assert!(matches!(state.log.token(4).unwrap().goal, Goal::JsxTag));
        assert_eq!(state.log.token(3).unwrap().span.start, 11);
    }
}
