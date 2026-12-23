use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::keyword_head::{parse_identifier_or_keyword, required_property};
use crate::parser::primary::{parse_identifier_reference, record};
use crate::scanner::scan;
use crate::token::{Goal, Token, TokenKind};

pub(super) fn export_string(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    let item = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::StringLiteral {
        let kind = Kind::StringLiteral {
            extended_unicode_escape: item.flags.braced,
        };
        record(state, request.context, item, kind)
    } else {
        Err(ParseError::Miss)
    }
}

pub fn parse_module_export_name(
    src: &[u8],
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
    match parse_identifier_or_keyword(src, state, inner) {
        Err(ParseError::Miss) => export_string(src, state, request),
        result => result,
    }
}

pub fn parse_namespace_segment(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let dot = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if dot.kind == TokenKind::Dot {
        let inner = Request {
            pos: dot.span.stop,
            depth: request.depth - 1,
            ..request
        };
        state.log.push(dot)?;
        required_property(src, state, inner)
    } else {
        Err(ParseError::Miss)
    }
}

pub fn parse_single_parameter(
    src: &[u8],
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
    let name = parse_identifier_reference(src, state, inner)?;
    state.push(Node {
        span: name.span,
        context: request.context,
        kind: Kind::SingleParameter(name.id),
    })
}

pub(super) fn property_word(kind: TokenKind) -> bool {
    kind == TokenKind::PrivateIdentifier || NameRole::Property.accepts(kind)
}

fn record_property(
    state: &mut Parser,
    context: Context,
    item: Token,
) -> Result<Parsed, ParseError> {
    if item.kind == TokenKind::PrivateIdentifier {
        record(state, context, item, Kind::PrivateIdentifier)
    } else {
        record(state, context, item, Kind::Identifier)
    }
}

pub fn parse_property_access(
    src: &[u8],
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
    if request.depth == 1 {
        return Err(ParseError::Exhausted);
    }
    if !property_word(item.kind) {
        return Err(ParseError::Miss);
    }
    if item.preceding_line_break() {
        let next = match scan(src, item.span.stop, Goal::Normal, state.mode) {
            Ok(next) => next,
            Err(e) => return Err(ParseError::Lexical(e)),
        };
        if !next.preceding_line_break() && property_word(next.kind) {
            return Err(ParseError::Miss);
        }
    }
    record_property(state, request.context, item)
}

#[cfg(test)]
mod tests {
    use super::{
        parse_module_export_name, parse_namespace_segment, parse_property_access,
        parse_single_parameter,
    };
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
    fn export_strings_require_a_name_miss_and_keep_braced_escapes() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"'\\u{41}'";
        assert!(matches!(
            parse_module_export_name(src, &mut state, request(2)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_module_export_name(b"123", &mut state, request(3)),
            Err(ParseError::Miss)
        ));
        let Ok(string) = parse_module_export_name(src, &mut state, request(3)) else {
            panic!("expected a string")
        };
        assert!(matches!(
            state.node(string.id).unwrap().kind,
            Kind::StringLiteral {
                extended_unicode_escape: true
            }
        ));
        let Ok(name) = parse_module_export_name(b"#x", &mut state, request(3)) else {
            panic!("expected a hash name")
        };
        assert!(matches!(
            state.node(name.id).unwrap().kind,
            Kind::Identifier
        ));
        assert_eq!(state.log.checkpoint(), 2);
    }

    #[test]
    fn namespace_dot_commits_before_validation_and_child_depth() {
        let mut state = Parser::empty(Mode::Tsx);
        assert!(matches!(
            parse_namespace_segment(b"...", &mut state, request(1)),
            Err(ParseError::Miss)
        ));
        assert!(matches!(
            parse_namespace_segment(b".  1", &mut state, request(1)),
            Err(ParseError::SyntaxError { offset: 3 })
        ));
        assert!(matches!(
            parse_namespace_segment(b".  ", &mut state, request(3)),
            Err(ParseError::SyntaxError { offset: 1 })
        ));
        assert!(matches!(
            parse_namespace_segment(b".x", &mut state, request(2)),
            Err(ParseError::Exhausted)
        ));
        assert_eq!(state.log.checkpoint(), 3);
        let Ok(name) = parse_namespace_segment(b".\nclass", &mut state, request(3)) else {
            panic!("expected a namespace segment")
        };
        assert_eq!((name.span.start, name.span.stop), (2, 7));
        assert!(matches!(state.log.token(3).unwrap().kind, TokenKind::Dot));
        assert_eq!(state.log.checkpoint(), 5);
    }

    #[test]
    fn single_parameter_wraps_a_reference_in_the_enclosing_context() {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request(2);
        q.context.await_context = true;
        assert!(matches!(
            parse_single_parameter(b"await", &mut state, q),
            Err(ParseError::Miss)
        ));
        let Ok(param) = parse_single_parameter(b" x => x", &mut state, q) else {
            panic!("expected a single parameter")
        };
        let node = state.node(param.id).unwrap();
        let Kind::SingleParameter(id) = node.kind else {
            panic!("expected a parameter")
        };
        let name = state.node(id).unwrap();
        assert!(matches!(name.kind, Kind::Identifier));
        assert!(node.context.await_context && name.context.await_context);
        assert_eq!((node.span.start, node.span.stop), (1, 2));
        assert_eq!((name.span.start, name.span.stop), (1, 2));
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn property_peeks_before_the_child_and_only_follows_a_line_break() {
        let mut state = Parser::empty(Mode::Tsx);
        assert!(matches!(
            parse_property_access(b"/*", &mut state, request(1)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 2
            }))
        ));
        assert!(matches!(
            parse_property_access(b"\nx/*", &mut state, request(1)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_property_access(b"\nx/*", &mut state, request(2)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 4
            }))
        ));
        for src in [b"\n+/*".as_slice(), b"\nx #y", b"/*\n*/#x class"] {
            assert!(matches!(
                parse_property_access(src, &mut state, request(2)),
                Err(ParseError::Miss)
            ));
        }
        assert_eq!(state.log.checkpoint(), 0);
        let Ok(plain) = parse_property_access(b"class/*", &mut state, request(2)) else {
            panic!("expected a property name")
        };
        assert!(matches!(
            state.node(plain.id).unwrap().kind,
            Kind::Identifier
        ));
        let Ok(hash) = parse_property_access(b"\n#x\ny", &mut state, request(2)) else {
            panic!("expected a private name")
        };
        assert!(matches!(
            state.node(hash.id).unwrap().kind,
            Kind::PrivateIdentifier
        ));
        assert_eq!(hash.span.stop, 3);
        assert_eq!(state.log.checkpoint(), 2);
    }
}
