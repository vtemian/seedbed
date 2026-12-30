use crate::error::{ParseError, cut};
use crate::name_role::NameRole;
use crate::parser::full::{Context, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::named::read_module_export_name;
use crate::parser::namespace_word::allowed_name;
use crate::parser::primary::permits_reference;
use crate::parser::reader::{Input, scan};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};

struct Part {
    start: usize,
    is_type_only: bool,
    property: Option<NodeId>,
    token: Token,
    name: Parsed,
}

fn specifier_name(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    required: bool,
) -> Result<(Token, Parsed), ParseError> {
    let token = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if required && !allowed_name(request.context, token.kind, true) {
        return Err(ParseError::SyntaxError {
            offset: token.span.start,
        });
    }
    let result = read_module_export_name(src, state, request);
    let name = if required {
        cut(result, request.pos)
    } else {
        result
    }?;
    Ok((token, name))
}

fn alias_names(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    required: bool,
) -> Result<(Parsed, Token, Parsed), ParseError> {
    let key = read_module_export_name(src, state, request)?;
    let marker = match scan(src, key.span.stop, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if marker.kind != TokenKind::KwAs {
        return Err(ParseError::Miss);
    }
    if required && invalid_escape(request.context, marker.flags) {
        return Err(ParseError::SyntaxError {
            offset: marker.span.start,
        });
    }
    let inner = Request {
        pos: marker.span.stop,
        ..request
    };
    state.log.push(marker)?;
    let (token, name) = specifier_name(src, state, inner, required)?;
    Ok((key, token, name))
}

fn part_body(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    start: usize,
    form: (bool, bool),
) -> Result<Part, ParseError> {
    let (typed, alias) = form;
    if alias {
        let first = match scan(src, request.pos, Goal::Normal, state.mode) {
            Ok(item) => item,
            Err(e) => return Err(ParseError::Lexical(e)),
        };
        let special = if typed {
            TokenKind::KwAs
        } else {
            TokenKind::KwType
        };
        let (key, token, name) = alias_names(src, state, request, first.kind != special)?;
        Ok(Part {
            start,
            is_type_only: typed,
            property: Some(key.id),
            token,
            name,
        })
    } else {
        let (token, name) = specifier_name(src, state, request, false)?;
        Ok(Part {
            start,
            is_type_only: typed,
            property: None,
            token,
            name,
        })
    }
}

fn part(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    typed: bool,
    alias: bool,
) -> Result<Part, ParseError> {
    let first = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    let start = first.span.start;
    if typed {
        if first.kind != TokenKind::KwType {
            return Err(ParseError::Miss);
        }
        let inner = Request {
            pos: first.span.stop,
            ..request
        };
        state.log.push(first)?;
        part_body(src, state, inner, start, (true, alias))
    } else {
        part_body(src, state, request, start, (false, alias))
    }
}

fn attempt(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    typed: bool,
    alias: bool,
) -> Result<Part, ParseError> {
    let saved = state.log.checkpoint();
    let result = part(src, state, request, typed, alias);
    if matches!(result, Err(ParseError::Miss)) {
        state.log.rewind(saved);
    }
    result
}

fn specifier_parts(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Part, ParseError> {
    match attempt(src, state, request, true, true) {
        Err(ParseError::Miss) => {}
        result => return result,
    }
    match attempt(src, state, request, false, true) {
        Err(ParseError::Miss) => {}
        result => return result,
    }
    match attempt(src, state, request, true, false) {
        Err(ParseError::Miss) => {}
        result => return result,
    }
    attempt(src, state, request, false, false)
}

fn valid_target(context: Context, kind: TokenKind) -> bool {
    kind == TokenKind::PrivateIdentifier
        || (NameRole::Ordinary.accepts(kind) && permits_reference(context, kind))
}

fn publish(
    state: &mut Parser,
    context: Context,
    importing: bool,
    part: &Part,
) -> Result<Parsed, ParseError> {
    if importing && !valid_target(context, part.token.kind) {
        return Err(ParseError::SyntaxError {
            offset: part.token.span.start,
        });
    }
    let kind = if importing {
        Kind::ImportSpecifier {
            is_type_only: part.is_type_only,
            property_name: part.property,
            name: part.name.id,
        }
    } else {
        Kind::ExportSpecifier {
            is_type_only: part.is_type_only,
            property_name: part.property,
            name: part.name.id,
        }
    };
    state.push(Node {
        span: Span {
            start: part.start,
            stop: part.name.span.stop,
        },
        context,
        kind,
    })
}

fn specifier(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    importing: bool,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let inner = Request {
        depth: request.depth - 1,
        ..request
    };
    let item = specifier_parts(src, state, inner)?;
    publish(state, request.context, importing, &item)
}

pub(super) fn read_import_specifier(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    specifier(src, state, request, true)
}

pub(super) fn read_export_specifier(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    specifier(src, state, request, false)
}

pub fn parse_import_specifier(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_import_specifier(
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

pub fn parse_export_specifier(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    read_export_specifier(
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
    use super::{Input, parse_export_specifier as export, parse_import_specifier as import};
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
    fn rejected_alias_attempts_keep_only_the_selected_type_and_name() {
        let mut state = Parser::empty(Mode::Ts);
        let q = Request {
            pos: 0,
            depth: 3,
            context: Context::root(),
        };
        let src = Input {
            src: b"type as,",
            entry: None,
            ahead: None,
            javascript: None,
        };
        let Ok(part) = super::specifier_parts(src, &mut state, q) else {
            panic!("expected type-only name")
        };
        assert!(part.is_type_only);
        assert!(part.property.is_none());
        assert_eq!((part.start, part.name.span.stop), (0, 7));
        assert_eq!(part.token.span.start, 5);
        assert_eq!(state.log.checkpoint(), 2);
        let comma = Input {
            src: b",",
            entry: None,
            ahead: None,
            javascript: None,
        };
        assert!(matches!(
            super::specifier_parts(comma, &mut state, q),
            Err(ParseError::Miss)
        ));
        assert_eq!(state.log.checkpoint(), 2);
        assert_eq!(state.log.token(1).unwrap().span.start, 5);
    }

    #[test]
    fn ambiguous_type_and_as_keep_only_the_selected_tokens() {
        let mut state = Parser::empty(Mode::Ts);
        for (src, typed, key, start, count) in [
            ("type", false, None, 0, 1),
            ("type as", true, None, 5, 2),
            ("type as X", false, Some(0), 8, 3),
            ("type as as", false, Some(0), 8, 3),
            ("type as as Y", true, Some(5), 11, 4),
            ("type X as Y", true, Some(5), 10, 4),
            ("#x as #y", false, Some(0), 6, 3),
        ] {
            let at = state.log.checkpoint();
            let Ok(item) = import(src.as_bytes(), &mut state, request(4)) else {
                panic!("expected an import specifier for {src}")
            };
            let Kind::ImportSpecifier {
                is_type_only,
                property_name,
                name,
            } = state.node(item.id).unwrap().kind
            else {
                panic!("expected an import node")
            };
            assert_eq!(is_type_only, typed);
            assert_eq!(
                property_name.map(|id| state.node(id).unwrap().span.start),
                key
            );
            assert_eq!(state.node(name).unwrap().span.start, start);
            assert_eq!((item.span.start, item.span.stop), (0, src.len()));
            assert_eq!(state.log.checkpoint(), at + count);
            assert_eq!(state.log.token(at + count - 1).unwrap().span.start, start);
        }
        let saved = state.log.checkpoint();
        assert!(matches!(
            export(b"}", &mut state, request(4)),
            Err(ParseError::Miss)
        ));
        assert_eq!(state.log.checkpoint(), saved);
        assert!(matches!(
            state.log.token(saved - 1).unwrap().kind,
            TokenKind::PrivateIdentifier
        ));
    }

    #[test]
    fn quoted_names_and_markers_keep_distinct_ranges() {
        let mut state = Parser::empty(Mode::Tsx);
        let Ok(item) = export(b"  type as as 'x',", &mut state, request(4)) else {
            panic!("expected an export specifier")
        };
        let Kind::ExportSpecifier {
            is_type_only: true,
            property_name: Some(key),
            name,
        } = state.node(item.id).unwrap().kind
        else {
            panic!("expected a type alias")
        };
        assert_eq!((item.span.start, item.span.stop), (2, 16));
        assert_eq!(state.node(key).unwrap().span.start, 7);
        let child = state.node(name).unwrap();
        assert!(matches!(child.kind, Kind::StringLiteral { .. }));
        assert_eq!(child.span.start, 13);
        assert_eq!(state.log.checkpoint(), 4);
    }

    #[test]
    fn only_a_selected_import_target_is_checked_as_a_binding() {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request(4);
        q.context.await_context = true;
        q.context.yield_context = true;
        for (src, expected) in [
            ("default", 0),
            ("x as 'y'", 5),
            ("type X as class", 10),
            ("x as await", 5),
            ("type yield", 5),
        ] {
            assert!(matches!(
                import(src.as_bytes(), &mut state, q),
                Err(ParseError::SyntaxError { offset }) if offset == expected
            ));
            assert!(export(src.as_bytes(), &mut state, q).is_ok());
        }
        assert!(import(b"'key' as local", &mut state, q).is_ok());
        assert!(import(b"yield as local", &mut state, q).is_ok());
    }

    #[test]
    fn a_required_alias_commits_and_checks_the_escape() {
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(4);
        for (src, expected) in [("x as  ", 4), ("x as  }", 6), (r"x \u0061s y", 2)] {
            assert!(matches!(
                export(src.as_bytes(), &mut state, q),
                Err(ParseError::SyntaxError { offset }) if offset == expected
            ));
        }
        assert!(import(br"ty\u0070e \u0061s X", &mut state, q).is_ok());
        q.context.type_probe = true;
        assert!(export(br"x \u0061s y", &mut state, q).is_ok());
    }

    #[test]
    fn lexical_errors_and_depth_exhaustion_do_not_trigger_fallback() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            export(b"/*", &mut state, request(0)),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            export(b"/*", &mut state, request(1)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 2
            }))
        ));
        assert!(matches!(
            import(b"type as /*", &mut state, request(4)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 10
            }))
        ));
        assert!(matches!(
            import(b"x", &mut state, request(3)),
            Err(ParseError::Exhausted)
        ));
    }

    #[test]
    fn logical_stars_preserve_alias_selection_and_rollback() {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request(4);
        q.pos = 1;
        let src = Input {
            src: b"T\n* type\n* as\n* X,",
            entry: Some(0),
            ahead: None,
            javascript: None,
        };
        assert!(matches!(
            import(src.src, &mut state, q),
            Err(ParseError::Miss)
        ));
        let Ok(item) = super::read_import_specifier(src, &mut state, q) else {
            panic!("expected alias after retry")
        };
        let Kind::ImportSpecifier {
            is_type_only: false,
            property_name: Some(key),
            name,
        } = state.node(item.id).unwrap().kind
        else {
            panic!("expected a plain alias")
        };
        assert_eq!((item.span.start, item.span.stop), (4, 17));
        assert_eq!(state.node(key).unwrap().span.start, 4);
        assert_eq!(state.node(name).unwrap().span.start, 16);
        assert_eq!(state.log.checkpoint(), 3);
        assert!(matches!(state.log.token(1).unwrap().kind, TokenKind::KwAs));
        assert!(state.log.token(2).unwrap().preceding_line_break());
        q.pos = item.span.stop;
        assert!(matches!(
            super::read_import_specifier(src, &mut state, q),
            Err(ParseError::Miss)
        ));
        assert_eq!(state.log.checkpoint(), 3);
    }

    #[test]
    fn logical_quoted_alias_keeps_the_physical_import_error_byte() {
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(4);
        q.pos = 1;
        let src = Input {
            src: b"Ttype\n* X\n* as\n* 'y',",
            entry: Some(0),
            ahead: None,
            javascript: None,
        };
        let Ok(item) = super::read_export_specifier(src, &mut state, q) else {
            panic!("expected a type-only export")
        };
        assert!(matches!(
            state.node(item.id).unwrap().kind,
            Kind::ExportSpecifier {
                is_type_only: true,
                property_name: Some(_),
                ..
            }
        ));
        assert_eq!((item.span.start, item.span.stop), (1, 20));
        assert_eq!(state.log.checkpoint(), 4);
        assert!(matches!(
            super::read_import_specifier(src, &mut state, q),
            Err(ParseError::SyntaxError { offset: 17 })
        ));
    }
}
