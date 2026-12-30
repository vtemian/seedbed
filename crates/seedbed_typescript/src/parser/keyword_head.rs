use crate::error::{ParseError, cut};
use crate::name_role::NameRole;
use crate::parser::full::{Kind, Node, Parsed, Parser, Request};
use crate::parser::primary::{
    read_fixed_leaf, read_property_identifier, read_super_keyword, record,
};
use crate::parser::reader::{Input, scan};
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};

pub fn parse_import_head(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_import_head(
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

pub(super) fn read_import_head(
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
    if item.kind == TokenKind::KwImport {
        let next = match scan(src, item.span.stop, Goal::Normal, state.mode) {
            Ok(next) => next,
            Err(e) => return Err(ParseError::Lexical(e)),
        };
        if next.kind == TokenKind::LeftParen || next.kind == TokenKind::Less {
            return record(state, request.context, item, Kind::ImportKeyword);
        }
    }
    Err(ParseError::Miss)
}

pub fn parse_super_expression(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_super_expression(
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

pub(super) fn read_super_expression(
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
    let keyword = read_super_keyword(src, state, inner)?;
    let offset = keyword.span.stop;
    let next = match scan(src, offset, Goal::Normal, state.mode) {
        Ok(next) => next,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if next.kind == TokenKind::LeftParen
        || next.kind == TokenKind::Dot
        || next.kind == TokenKind::LeftBracket
    {
        Ok(keyword)
    } else {
        Err(ParseError::SyntaxError { offset })
    }
}

pub fn parse_identifier_or_keyword(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_identifier_or_keyword(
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

pub(super) fn read_identifier_or_keyword(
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
    match read_property_identifier(src, state, inner) {
        Err(ParseError::Miss) => read_fixed_leaf(
            src,
            state,
            request,
            TokenKind::PrivateIdentifier,
            Kind::Identifier,
        ),
        result => result,
    }
}

pub(super) fn property_or_eof(kind: TokenKind) -> bool {
    kind == TokenKind::PrivateIdentifier
        || NameRole::Property.accepts(kind)
        || kind == TokenKind::Eof
}

pub(super) fn read_required_property(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    let next = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(next) => next,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if property_or_eof(next.kind) {
        cut(read_identifier_or_keyword(src, state, request), request.pos)
    } else {
        Err(ParseError::SyntaxError {
            offset: next.span.start,
        })
    }
}

fn meta_tail(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    first: Token,
) -> Result<Parsed, ParseError> {
    let dot = match scan(src, first.span.stop, Goal::Normal, state.mode) {
        Ok(dot) => dot,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if dot.kind == TokenKind::Dot {
        let start = first.span.start;
        let keyword = first.kind;
        let pos = dot.span.stop;
        state.log.push(first)?;
        state.log.push(dot)?;
        let name = read_required_property(src, state, Request { pos, ..request })?;
        state.push(Node {
            span: Span {
                start,
                stop: name.span.stop,
            },
            context: request.context,
            kind: Kind::MetaProperty {
                keyword,
                name: name.id,
            },
        })
    } else {
        Err(ParseError::Miss)
    }
}

pub fn parse_meta_property(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_meta_property(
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

pub(super) fn read_meta_property(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let first = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(first) => first,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if first.kind == TokenKind::KwNew || first.kind == TokenKind::KwImport {
        let inner = Request {
            depth: request.depth - 1,
            ..request
        };
        meta_tail(src, state, inner, first)
    } else {
        Err(ParseError::Miss)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        parse_identifier_or_keyword, parse_import_head, parse_meta_property, parse_super_expression,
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
    fn import_peeks_without_committing_the_opening_delimiter() {
        for src in [b"import (", b"import\n<"] {
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                parse_meta_property(src, &mut state, request(1)),
                Err(ParseError::Miss)
            ));
            let Ok(head) = parse_import_head(src, &mut state, request(1)) else {
                panic!("expected an import head")
            };
            assert_eq!(head.span.stop, 6);
            assert!(matches!(
                state.node(head.id).unwrap().kind,
                Kind::ImportKeyword
            ));
            assert!(matches!(
                parse_import_head(b"import.meta", &mut state, request(1)),
                Err(ParseError::Miss)
            ));
            assert!(matches!(
                parse_import_head(b"import /*", &mut state, request(1)),
                Err(ParseError::Lexical(LexError::UnterminatedComment {
                    offset: 9
                }))
            ));
            assert_eq!(state.log.checkpoint(), 1);
        }
    }

    #[test]
    fn super_commits_the_keyword_before_invalid_suffixes() {
        for src in [b"super(", b"super.", b"super["] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                parse_super_expression(src, &mut state, request(1)),
                Err(ParseError::Exhausted)
            ));
            let Ok(head) = parse_super_expression(src, &mut state, request(2)) else {
                panic!("expected a super head")
            };
            assert_eq!(head.span.stop, 5);
            assert_eq!(state.log.checkpoint(), 1);
        }
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_super_expression(b"super  x", &mut state, request(2)),
            Err(ParseError::SyntaxError { offset: 5 })
        ));
        assert!(matches!(
            parse_super_expression(b"super /*", &mut state, request(2)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 8
            }))
        ));
        assert_eq!(state.log.checkpoint(), 2);
    }

    #[test]
    fn meta_properties_keep_the_keyword_and_an_identifier_child() {
        for (src, key, kind) in [
            (
                b" new.#x".as_slice(),
                TokenKind::KwNew,
                TokenKind::PrivateIdentifier,
            ),
            (b" import.class", TokenKind::KwImport, TokenKind::KwClass),
        ] {
            let mut state = Parser::empty(Mode::Ts);
            let Ok(meta) = parse_meta_property(src, &mut state, request(3)) else {
                panic!("expected a meta property")
            };
            let Kind::MetaProperty { keyword, name } = state.node(meta.id).unwrap().kind else {
                panic!("expected a meta property node")
            };
            assert!(keyword == key);
            assert_eq!((meta.span.start, meta.span.stop), (1, src.len()));
            let child = state.node(name).unwrap();
            assert!(matches!(child.kind, Kind::Identifier));
            assert_eq!(child.span.stop, meta.span.stop);
            assert_eq!(state.log.checkpoint(), 3);
            assert!(state.log.token(2).unwrap().kind == kind);
        }
    }

    #[test]
    fn property_peek_precedes_the_depth_check_and_cut() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_identifier_or_keyword(b"#x", &mut state, request(1)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_meta_property(b"new.  1", &mut state, request(1)),
            Err(ParseError::SyntaxError { offset: 6 })
        ));
        assert!(matches!(
            parse_meta_property(b"new.   ", &mut state, request(3)),
            Err(ParseError::SyntaxError { offset: 4 })
        ));
        assert!(matches!(
            parse_meta_property(b"new.target", &mut state, request(2)),
            Err(ParseError::Exhausted)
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
    fn active_keyword_lookahead_and_meta_children_share_the_entry() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let mut q = request(3);
            q.pos = 1;
            let Ok(head) = super::read_import_head(active(b"X\n* import\n* ("), &mut state, q)
            else {
                panic!("expected active keyword head")
            };
            assert_eq!((head.span.start, head.span.stop), (4, 10));
            assert!(
                super::read_super_expression(active(b"X\n* super\n* ["), &mut state, q).is_ok()
            );
            assert!(super::read_identifier_or_keyword(active(b"X\n* #k"), &mut state, q).is_ok());
            assert_eq!(state.log.checkpoint(), 3);
            let src = b"X\n* import\n* .\n* meta";
            let Ok(meta) = super::read_meta_property(active(src), &mut state, q) else {
                panic!("expected active keyword head")
            };
            assert_eq!((meta.span.start, meta.span.stop), (4, src.len()));
            assert_eq!(state.log.checkpoint(), 6);
            assert!(state.log.token(4).unwrap().kind == TokenKind::Dot);
            assert!(state.log.token(5).unwrap().preceding_line_break());
            assert!(matches!(
                super::read_meta_property(active(b"X\n* import\n* .\n* )"), &mut state, q),
                Err(ParseError::SyntaxError { offset: 17 })
            ));
        }
    }
}
