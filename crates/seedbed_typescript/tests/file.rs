#[cfg(test)]
mod tests {
    use seedbed_typescript::CheckError::DuplicateJsxAttribute;
    use seedbed_typescript::CheckedError::{Check, Parse};
    use seedbed_typescript::LexError::{
        InvalidPosition, InvalidUtf8, UnexpectedByte, UnterminatedComment,
    };
    use seedbed_typescript::Mode::{Ts, Tsx};
    use seedbed_typescript::NodeKind::{EndOfFileToken, ExpressionStatement, SourceFile};
    use seedbed_typescript::ParseError::{Exhausted, Lexical, SyntaxError};
    use seedbed_typescript::{Goal, Parser, TokenKind, parse, parse_checked, parse_file};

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

    #[test]
    fn source_file_includes_trailing_trivia_and_exactly_one_eof() {
        let cases = [
            ("", Ts, 0, 0, 0),
            ("/* empty */", Tsx, 0, 0, 0),
            (" x; y;// tail", Ts, 6, 2, 4),
            (" <Box/>;\n", Tsx, 8, 1, 5),
        ];
        for (src, mode, stop, count, tokens) in cases {
            let tree = parse(src.as_bytes(), mode).ok().unwrap();
            let root = tree.arena.node(tree.root).unwrap();
            assert_eq!((root.span.start, root.span.stop), (0, src.len()));
            let SourceFile {
                statements,
                end_of_file,
            } = &root.kind
            else {
                panic!("expected a source file");
            };
            assert_eq!((statements.span.start, statements.span.stop), (0, stop));
            assert_eq!(statements.values.len(), count);
            assert!(!statements.trailing_comma);
            let end = tree.arena.node(*end_of_file).unwrap();
            assert!(matches!(end.kind, EndOfFileToken));
            assert_eq!((end.span.start, end.span.stop), (src.len(), src.len()));
            assert_eq!(tree.log.checkpoint(), tokens + 1);
            for i in 0..tokens {
                assert!(tree.log.token(i).unwrap().kind != TokenKind::Eof);
            }
            let eof = tree.log.token(tokens).unwrap();
            assert!(matches!(eof.kind, TokenKind::Eof));
            assert!(matches!(eof.goal, Goal::Normal));
            assert_eq!((eof.span.start, eof.span.stop), (src.len(), src.len()));
            if stop == src.len() {
                assert!(eof.leading.is_empty());
            } else {
                assert_eq!(eof.leading.len(), 1);
                let span = eof.leading[0].span;
                assert_eq!((span.start, span.stop), (stop, src.len()));
            }
        }
    }

    #[test]
    fn trailing_tokens_report_their_start_but_cuts_keep_their_own_offsets() {
        let src = "x; /* π */ )";
        assert!(matches!(
            parse(src.as_bytes(), Ts),
            Err(SyntaxError { offset }) if offset == src.len() - 1
        ));
        assert!(matches!(
            parse(b"x; if /* gap */ x;", Tsx),
            Err(SyntaxError { offset: 5 })
        ));
        assert!(matches!(
            parse(b"x; /*", Ts),
            Err(Lexical(UnterminatedComment { offset: 5 }))
        ));
    }

    #[test]
    fn deep_groups_exhaust_the_default_budget() {
        let src = format!("{}x{};", "(".repeat(100), ")".repeat(100));
        assert!(matches!(parse(src.as_bytes(), Ts), Err(Exhausted)));
        assert!(matches!(
            parse_checked(src.as_bytes(), Ts),
            Err(Parse(Exhausted))
        ));
    }

    #[test]
    fn malformed_utf8_precedes_syntax_and_depth_errors() {
        let mut deep = format!("{}x{};", "(".repeat(100), ")".repeat(100)).into_bytes();
        deep.push(0xff);
        let cases = [
            (b"/*\xf0\x9f\x8d\x90\xe2\x82*/\xff".as_slice(), 6),
            (b"x;//\xed\xa0\x80\n", 4),
            (b"/x\xc0\x80/;", 2),
            (b") /*\x80*/", 4),
            (deep.as_slice(), deep.len() - 1),
        ];
        for mode in [Ts, Tsx] {
            for (src, expected) in cases {
                assert!(matches!(
                    parse(src, mode),
                    Err(Lexical(InvalidUtf8 { offset })) if offset == expected
                ));
                assert!(matches!(
                    parse_checked(src, mode),
                    Err(Parse(Lexical(InvalidUtf8 { offset }))) if offset == expected
                ));
            }
        }
    }

    #[test]
    fn nul_is_valid_utf8_but_not_an_ordinary_token() {
        for mode in [Ts, Tsx] {
            let src = b"/*\0*/x;//\0";
            assert!(parse(src, mode).is_ok());
            assert!(parse_checked(src, mode).is_ok());
            assert!(matches!(
                parse(b"x;\0", mode),
                Err(Lexical(UnexpectedByte { offset: 2 }))
            ));
            assert!(matches!(
                parse_checked(b"x;\0", mode),
                Err(Parse(Lexical(UnexpectedByte { offset: 2 })))
            ));
        }
    }

    #[test]
    fn checked_success_preserves_the_tree_and_token_trace() {
        assert!(parse_checked(b"const id = <T>(x:T)=>x;", Ts).is_ok());
        let src = b"<a x={1} X={2}/>;\n";
        let tree = parse_checked(src, Tsx).ok().unwrap();
        let root = tree.arena.node(tree.root).unwrap();
        assert_eq!((root.span.start, root.span.stop), (0, src.len()));
        let SourceFile { statements, .. } = &root.kind else {
            panic!("expected a checked source file");
        };
        assert_eq!(statements.values.len(), 1);
        let statement = tree.arena.node(statements.values[0]).unwrap();
        assert!(matches!(statement.kind, ExpressionStatement { .. }));
        assert_eq!((statement.span.start, statement.span.stop), (0, 17));
        assert_eq!(tree.log.checkpoint(), 16);
        let attr = tree.log.token(7).unwrap();
        assert!(matches!(attr.goal, Goal::JsxTag));
        assert_eq!(&src[attr.span.start..attr.span.stop], b"X");
        let eof = tree.log.token(15).unwrap();
        assert!(matches!(eof.kind, TokenKind::Eof));
        assert!(eof.preceding_line_break());
    }

    #[test]
    fn duplicate_attributes_are_checked_only_after_a_complete_parse() {
        let duplicate = b"<a x={1} x={2}/>;";
        assert!(parse(duplicate, Tsx).is_ok());
        assert!(matches!(
            parse_checked(duplicate, Tsx),
            Err(Check(DuplicateJsxAttribute { offset: 9 }))
        ));
        assert!(matches!(
            parse_checked(b"<a x={1} x={2}/>; )", Tsx),
            Err(Parse(SyntaxError { offset: 18 }))
        ));
        assert!(matches!(
            parse_checked(b"<a x={1} x={2}/>; /*", Tsx),
            Err(Parse(Lexical(UnterminatedComment { offset: 20 })))
        ));
    }
}
