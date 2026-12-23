use crate::error::ParseError;
use crate::parser::full::{Parsed, Parser, Request};
use crate::parser::named_list::{parse_named_exports, parse_named_imports};
use crate::parser::namespace_word::{parse_namespace_export, parse_namespace_import};

pub fn parse_named_bindings(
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
    match parse_namespace_import(src, state, inner) {
        Err(ParseError::Miss) => parse_named_imports(src, state, inner),
        result => result,
    }
}

pub fn parse_export_clause(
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
    match parse_named_exports(src, state, inner) {
        Err(ParseError::Miss) => parse_namespace_export(src, state, inner),
        result => result,
    }
}

#[cfg(test)]
mod tests {
    use super::{parse_export_clause, parse_named_bindings};
    use crate::full::{Context, Parser, Request};
    use crate::{Mode, ParseError};

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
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
}
