#[cfg(test)]
mod tests {
    use seedbed_typescript::LexError::{InvalidPosition, UnterminatedComment};
    use seedbed_typescript::Mode::{Ts, Tsx};
    use seedbed_typescript::NodeKind::ExpressionStatement;
    use seedbed_typescript::ParseError::{Exhausted, Lexical, SyntaxError};
    use seedbed_typescript::{Parser, parse_file};

    #[test]
    fn empty_and_trivia_only_files_leave_eof_for_the_caller() {
        for mode in [Ts, Tsx] {
            for src in [b"".as_slice(), b" /* a */ // b\n"] {
                let mut parser = Parser::empty(mode);
                let items = parse_file(src, &mut parser, 0, 16).ok().unwrap();
                assert!(items.values.is_empty());
                assert!(!items.trailing_comma);
                assert_eq!((items.span.start, items.span.stop), (0, 0));
                assert_eq!(parser.log.checkpoint(), 0);
            }
        }
    }

    #[test]
    fn elements_start_at_the_cursor_and_end_before_unmatched_input() {
        let src = b"p  x; y; /* tail */ )";
        let mut parser = Parser::empty(Tsx);
        let prefix = parser.ident(src, 0).ok().unwrap();
        let items = parse_file(src, &mut parser, prefix.span.stop, 16)
            .ok()
            .unwrap();
        assert_eq!((items.span.start, items.span.stop), (1, 8));
        assert_eq!(items.values.len(), 2);
        assert!(!items.trailing_comma);
        let first = parser.arena.node(items.values[0]).unwrap();
        assert_eq!((first.span.start, first.span.stop), (3, 5));
        assert_eq!(parser.log.checkpoint(), 5);
        assert!(parser.log.token(5).is_none());
    }

    #[test]
    fn a_missed_statement_ends_the_list_but_errors_propagate() {
        let invalid = parse_file(b"x;", &mut Parser::empty(Ts), 3, 16);
        assert!(matches!(
            invalid,
            Err(Lexical(InvalidPosition { offset: 3 }))
        ));
        let comment = parse_file(b"x; /*", &mut Parser::empty(Ts), 0, 16);
        assert!(matches!(
            comment,
            Err(Lexical(UnterminatedComment { offset: 5 }))
        ));
        let broken = parse_file(b"x; y ", &mut Parser::empty(Ts), 0, 16);
        assert!(matches!(broken, Err(SyntaxError { offset: 4 })));
    }

    #[test]
    fn siblings_reuse_the_same_depth_budget_in_source_order() {
        for depth in [0, 1, 8] {
            let short = parse_file(b"x;", &mut Parser::empty(Ts), 0, depth);
            assert!(matches!(short, Err(Exhausted)));
        }
        let src = b"x;".repeat(1024);
        let mut parser = Parser::empty(Ts);
        let items = parse_file(&src, &mut parser, 0, 9).ok().unwrap();
        assert_eq!((items.span.start, items.span.stop), (0, src.len()));
        assert_eq!(items.values.len(), 1024);
        assert_eq!(parser.log.checkpoint(), 2048);
        for (i, id) in items.values.into_iter().enumerate() {
            let node = parser.arena.node(id).unwrap();
            assert!(matches!(node.kind, ExpressionStatement { .. }));
            assert_eq!((node.span.start, node.span.stop), (2 * i, 2 * i + 2));
        }
    }
}
