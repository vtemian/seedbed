use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::keyword_head::{read_identifier_or_keyword, read_required_property};
use crate::parser::primary::{read_identifier_reference, record};
use crate::parser::reader::{Input, scan};
use crate::token::{Goal, Token, TokenKind};

pub(super) fn read_export_string(
    src: Input<'_, '_>,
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
    read_module_export_name(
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

pub(super) fn read_module_export_name(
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
    match read_identifier_or_keyword(src, state, inner) {
        Err(ParseError::Miss) => read_export_string(src, state, request),
        result => result,
    }
}

pub fn parse_namespace_segment(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_namespace_segment(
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

pub(super) fn read_namespace_segment(
    src: Input<'_, '_>,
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
        read_required_property(src, state, inner)
    } else {
        Err(ParseError::Miss)
    }
}

pub fn parse_single_parameter(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_single_parameter(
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

pub(super) fn read_single_parameter(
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
    let name = read_identifier_reference(src, state, inner)?;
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
    read_property_access(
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

pub(super) fn read_property_access(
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

    fn active(src: &[u8]) -> super::Input<'_, '_> {
        super::Input {
            src,
            entry: Some(0),
            ahead: None,
            javascript: None,
        }
    }

    #[test]
    fn logical_property_lookahead_keeps_the_following_line_break() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let q = Request {
                pos: 1,
                ..request(2)
            };
            assert!(matches!(
                super::read_property_access(active(b"x\n* #k next"), &mut state, q),
                Err(ParseError::Miss)
            ));
            assert!(matches!(
                super::read_property_access(active(b"x\n* #k/*"), &mut state, q),
                Err(ParseError::Lexical(LexError::UnterminatedComment {
                    offset: 8
                }))
            ));
            assert_eq!(state.log.checkpoint(), 0);
            let Ok(item) = super::read_property_access(active(b"x\n* #k\n* next"), &mut state, q)
            else {
                panic!("expected item")
            };
            assert_eq!((item.span.start, item.span.stop), (4, 6));
            assert!(matches!(
                state.node(item.id).unwrap().kind,
                Kind::PrivateIdentifier
            ));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(state.log.token(0).unwrap().preceding_line_break());
        }
    }

    #[test]
    fn logical_segments_and_parameters_use_the_active_reader_at_every_depth() {
        let q = Request {
            pos: 1,
            ..request(3)
        };
        let mut state = Parser::empty(Mode::Ts);
        let Ok(string) = super::read_module_export_name(active(b"x\n* 'p'"), &mut state, q) else {
            panic!("expected string")
        };
        assert_eq!((string.span.start, string.span.stop), (4, 7));
        let Ok(segment) =
            super::read_namespace_segment(active(b"x\n* .\n* default"), &mut state, q)
        else {
            panic!("expected segment")
        };
        assert_eq!((segment.span.start, segment.span.stop), (8, 15));
        let Ok(arg) = super::read_single_parameter(active(b"x\n* id"), &mut state, q) else {
            panic!("expected arg")
        };
        assert_eq!((arg.span.start, arg.span.stop), (4, 6));
        assert_eq!(state.log.checkpoint(), 4);
        assert!(state.log.token(1).unwrap().kind == TokenKind::Dot);
    }
}
