use crate::error::{ParseError, cut};
use crate::parser::full::{NodeId, Parsed, Parser, Request};
use crate::parser::named::parse_module_export_name;
use crate::parser::namespace_word::allowed_name;
use crate::parser::type_word::invalid_escape;
use crate::scanner::scan;
use crate::token::{Goal, Token, TokenKind};

struct Part {
    start: usize,
    is_type_only: bool,
    property: Option<NodeId>,
    token: Token,
    name: Parsed,
}

fn specifier_name(
    src: &[u8],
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
    let result = parse_module_export_name(src, state, request);
    let name = if required {
        cut(result, request.pos)
    } else {
        result
    }?;
    Ok((token, name))
}

fn alias_names(
    src: &[u8],
    state: &mut Parser,
    request: Request,
    required: bool,
) -> Result<(Parsed, Token, Parsed), ParseError> {
    let key = parse_module_export_name(src, state, request)?;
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
    src: &[u8],
    state: &mut Parser,
    request: Request,
    start: usize,
    typed: bool,
    alias: bool,
) -> Result<Part, ParseError> {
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
    src: &[u8],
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
        part_body(src, state, inner, start, true, alias)
    } else {
        part_body(src, state, request, start, false, alias)
    }
}

fn attempt(
    src: &[u8],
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

fn specifier_parts(src: &[u8], state: &mut Parser, request: Request) -> Result<Part, ParseError> {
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

#[cfg(test)]
mod tests {
    use super::specifier_parts;
    use crate::full::{Context, Parser, Request};
    use crate::{Mode, ParseError};

    #[test]
    fn rejected_alias_attempts_keep_only_the_selected_type_and_name() {
        let mut state = Parser::empty(Mode::Ts);
        let q = Request {
            pos: 0,
            depth: 3,
            context: Context::root(),
        };
        let Ok(part) = specifier_parts(b"type as,", &mut state, q) else {
            panic!("expected type-only name")
        };
        assert!(part.is_type_only);
        assert!(part.property.is_none());
        assert_eq!((part.start, part.name.span.stop), (0, 7));
        assert_eq!(part.token.span.start, 5);
        assert_eq!(state.log.checkpoint(), 2);
        assert!(matches!(
            specifier_parts(b",", &mut state, q),
            Err(ParseError::Miss)
        ));
        assert_eq!(state.log.checkpoint(), 2);
        assert_eq!(state.log.token(1).unwrap().span.start, 5);
    }
}
