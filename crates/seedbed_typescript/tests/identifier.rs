#[cfg(test)]
mod tests {
    use seedbed_typescript::LexError::UnexpectedByte;
    use seedbed_typescript::ParseError::{Lexical, Miss};
    use seedbed_typescript::{Goal, Mode, NodeKind, Parser, TokenKind, TriviaKind};

    #[test]
    fn identifier_nodes_preserve_the_original_tokens_across_failures() {
        let src = b"/*x*/number x if";
        let mut parser = Parser::empty(Mode::Ts);
        let number = parser.ident(src, 0).ok().unwrap();
        let x = parser.ident(src, number.span.stop).ok().unwrap();
        assert_eq!((number.span.start, number.span.stop), (5, 11));
        assert_eq!((x.span.start, x.span.stop), (12, 13));
        assert_eq!(parser.log.checkpoint(), 2);
        for input in [&src[..], b"/*x*/number x const", b"/*x*/number x"] {
            assert!(matches!(parser.ident(input, x.span.stop), Err(Miss)));
            assert_eq!(parser.log.checkpoint(), 2);
        }
        let bad = parser.ident(b"/*x*/number x \0", x.span.stop);
        assert!(matches!(bad, Err(Lexical(UnexpectedByte { offset: 14 }))));
        assert_eq!(parser.log.checkpoint(), 2);
        assert!(parser.log.token(2).is_none());
        let first = parser.log.token(0).unwrap();
        assert!(matches!(first.kind, TokenKind::KwNumber));
        assert!(matches!(
            first.leading[0].kind,
            TriviaKind::BlockComment { .. }
        ));
        let second = parser.log.token(1).unwrap();
        assert!(matches!(second.kind, TokenKind::Identifier));
        for (parsed, token) in [(number, first), (x, second)] {
            let node = parser.arena.node(parsed.id).unwrap();
            assert!(matches!(node.kind, NodeKind::Identifier));
            assert!(matches!(token.goal, Goal::Normal));
            let expected = (parsed.span.start, parsed.span.stop);
            assert_eq!((node.span.start, node.span.stop), expected);
            assert_eq!((token.span.start, token.span.stop), expected);
        }
    }
}
