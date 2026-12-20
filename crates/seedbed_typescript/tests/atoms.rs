#[cfg(test)]
mod tests {
    use std::mem::discriminant;

    use seedbed_typescript::Goal::{JsxTag, Normal, Regex};
    use seedbed_typescript::LexError::{
        BigintFraction, HexDigitExpected, UnexpectedByte, UnterminatedRegex,
    };
    use seedbed_typescript::NodeKind::{
        BigIntLiteral, Identifier, NumericLiteral, RegularExpressionLiteral, StringLiteral,
    };
    use seedbed_typescript::ParseError::{Lexical, Miss};
    use seedbed_typescript::{
        Goal, Mode, NodeKind, Parsed, Parser, TokenKind, primary_atom, property_name,
    };

    fn check_leaf(
        parser: &Parser,
        leaf: &Parsed,
        node_kind: &NodeKind,
        expected: (TokenKind, Goal),
        stop: usize,
    ) {
        assert_eq!(parser.log.checkpoint(), 1);
        let (token_kind, goal) = expected;
        let token = parser.log.token(0).unwrap();
        let node = parser.arena.node(leaf.id).unwrap();
        assert_eq!(discriminant(&node.kind), discriminant(node_kind));
        assert_eq!(discriminant(&token.goal), discriminant(&goal));
        assert!(token.kind == token_kind);
        for span in [token.span, leaf.span, node.span] {
            assert_eq!((span.start, span.stop), (2, stop));
        }
    }

    #[test]
    fn atoms_log_only_the_successful_scanner_goal() {
        fn atom(src: &[u8], node: &NodeKind, token: TokenKind, goal: Goal, stop: usize) {
            let mut parser = Parser::empty(Mode::Ts);
            let leaf = primary_atom(src, &mut parser, 1).ok().unwrap();
            check_leaf(&parser, &leaf, node, (token, goal), stop);
        }
        atom(b"x if2;", &Identifier, TokenKind::Identifier, Normal, 5);
        atom(b"x number;", &Identifier, TokenKind::KwNumber, Normal, 8);
        atom(
            b"x 123;",
            &NumericLiteral,
            TokenKind::NumericLiteral,
            Normal,
            5,
        );
        atom(
            b"x 0xAB_CDn;",
            &BigIntLiteral,
            TokenKind::BigIntLiteral,
            Normal,
            10,
        );
        atom(
            b"x /ab/g;",
            &RegularExpressionLiteral,
            TokenKind::Regex,
            Regex,
            7,
        );
    }

    #[test]
    fn string_atoms_keep_leading_trivia_and_escape_flags() {
        for (src, fixed, braced) in [
            ("x\n'plain';", false, false),
            ("x\n\"\\u0061\\u{62}\";", true, true),
        ] {
            let mut parser = Parser::empty(Mode::Tsx);
            let leaf = primary_atom(src.as_bytes(), &mut parser, 1).ok().unwrap();
            check_leaf(
                &parser,
                &leaf,
                &StringLiteral,
                (TokenKind::StringLiteral, Normal),
                src.len() - 1,
            );
            let token = parser.log.token(0).unwrap();
            assert!(token.preceding_line_break());
            assert_eq!((token.flags.fixed, token.flags.braced), (fixed, braced));
        }
    }

    #[test]
    fn properties_accept_keywords_and_only_join_hyphens_in_jsx() {
        for (src, token, goal, stop) in [
            (&b"x const"[..], TokenKind::KwConst, Normal, 7),
            (b"x if", TokenKind::KwIf, JsxTag, 4),
            (b"x number", TokenKind::KwNumber, Normal, 8),
            (b"x data-name", TokenKind::Identifier, Normal, 6),
            (b"x data-name", TokenKind::Identifier, JsxTag, 11),
        ] {
            let mut parser = Parser::empty(Mode::Tsx);
            let name = property_name(src, &mut parser, 1, goal).ok().unwrap();
            check_leaf(&parser, &name, &Identifier, (token, goal), stop);
        }
    }

    #[test]
    fn misses_and_lexical_errors_preserve_the_prefix() {
        let mut parser = Parser::empty(Mode::Tsx);
        assert!(parser.ident(b"x", 0).is_ok());
        for src in [&b"x const"[..], b"x if", b"x (", b"x <", b"x", b"x /*end*/"] {
            assert!(matches!(primary_atom(src, &mut parser, 1), Err(Miss)));
        }
        for src in [&b"x 3"[..], b"x 3n", b"x 'a'", b"x (", b"x", b"x /*end*/"] {
            assert!(matches!(
                property_name(src, &mut parser, 1, JsxTag),
                Err(Miss)
            ));
        }
        let fraction = primary_atom(b"x 1.0n", &mut parser, 1);
        assert!(matches!(
            fraction,
            Err(Lexical(BigintFraction { offset: 2 }))
        ));
        let string = primary_atom(r"x '🍐\xZ';".as_bytes(), &mut parser, 1);
        assert!(matches!(
            string,
            Err(Lexical(HexDigitExpected { offset: 9 }))
        ));
        let regex = primary_atom(b"x  /bad\n", &mut parser, 1);
        assert!(matches!(
            regex,
            Err(Lexical(UnterminatedRegex { offset: 3 }))
        ));
        let name = property_name(b"x \0", &mut parser, 1, Normal);
        assert!(matches!(name, Err(Lexical(UnexpectedByte { offset: 2 }))));
        assert_eq!(parser.log.checkpoint(), 1);
        assert!(parser.log.token(1).is_none());
    }
}
