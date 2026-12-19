use crate::error::ParseError;
use crate::parser::{Parsed, Parser};
use crate::tree::NodeKind;

pub fn parse_type_parameter(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let param = state.ident(src, pos)?;
    state.node(param.span, NodeKind::TypeParameter { name: param.id })
}

#[cfg(test)]
mod tests {
    use crate::{LexError, Mode, NodeKind, ParseError, Parser, TokenKind, parse_type_parameter};

    #[test]
    fn parameter_wraps_the_name_and_leaves_the_comma() {
        let src = b"< /*x*/T,>";
        let mut state = Parser::empty(Mode::Tsx);
        let result = parse_type_parameter(src, &mut state, 1, 1).ok().unwrap();
        assert_eq!((result.span.start, result.span.stop), (7, 8));
        let parent = state.arena.node(result.id).unwrap();
        let NodeKind::TypeParameter { name } = parent.kind else {
            panic!("expected a type parameter");
        };
        let child = state.arena.node(name).unwrap();
        assert!(matches!(child.kind, NodeKind::Identifier));
        assert_eq!((child.span.start, child.span.stop), (7, 8));
        assert_eq!(state.log.checkpoint(), 1);
        let token = state.log.token(0).unwrap();
        assert!(matches!(token.kind, TokenKind::Identifier));
        assert_eq!(token.leading.len(), 2);
        assert!(matches!(
            parse_type_parameter(src, &mut state, 8, 1),
            Err(ParseError::Miss)
        ));
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn budget_is_checked_before_scanning() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_type_parameter(b"@", &mut state, 0, 0),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_type_parameter(b"@", &mut state, 0, 1),
            Err(ParseError::Lexical(LexError::UnexpectedByte { offset: 0 }))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }
}
