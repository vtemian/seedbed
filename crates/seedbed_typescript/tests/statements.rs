#[cfg(test)]
mod tests {
    use seedbed_typescript::LexError::UnterminatedRegex;
    use seedbed_typescript::Mode::{Ts, Tsx};
    use seedbed_typescript::NodeKind::{
        IfStatement, NumberKeyword, VariableDeclaration, VariableDeclarationList, VariableStatement,
    };
    use seedbed_typescript::ParseError::{Exhausted, Lexical, Miss, SyntaxError};
    use seedbed_typescript::{Parser, parse_statement, parse_variable_statement};

    #[test]
    fn exhausted_alternatives_do_not_fall_through() {
        let short = parse_statement(b";", &mut Parser::empty(Ts), 0, 1);
        assert!(matches!(short, Err(Exhausted)));
        let missing = parse_statement(b";", &mut Parser::empty(Ts), 0, 8);
        assert!(matches!(missing, Err(Miss)));
        let short = parse_variable_statement(b"const x=y;", &mut Parser::empty(Ts), 0, 7);
        assert!(matches!(short, Err(Exhausted)));
    }

    #[test]
    fn cuts_report_the_position_before_trivia_and_preserve_lexical_errors() {
        let cases = [
            ("const /*x*/ = y;", 5),
            ("const x : = y;", 7),
            ("const x: T ;", 10),
            ("const x = ;", 9),
            ("const x = 1 ", 11),
            ("if x;", 2),
            ("if ( ) x;", 4),
            ("if (a ;", 5),
            ("if (a) ;", 6),
            ("x /*tail*/", 1),
        ];
        for (src, expected) in cases {
            let result = parse_statement(src.as_bytes(), &mut Parser::empty(Ts), 0, 16);
            assert!(
                matches!(result, Err(SyntaxError { offset }) if offset == expected),
                "{src}"
            );
        }
        let bad = parse_statement(b"if (a) /x", &mut Parser::empty(Ts), 0, 16);
        assert!(matches!(bad, Err(Lexical(UnterminatedRegex { offset: 7 }))));
    }

    #[test]
    fn tsx_miss_preserves_a_nested_if_before_the_failed_statement() {
        let src = b"v; if(a) if(b) c; <T>(x:T)=>x;";
        let mut parser = Parser::empty(Tsx);
        let first = parse_statement(src, &mut parser, 0, 16).ok().unwrap();
        let hit = parse_statement(src, &mut parser, first.span.stop, 16)
            .ok()
            .unwrap();
        assert_eq!((hit.span.start, hit.span.stop), (3, 17));
        let saved = parser.log.checkpoint();
        let next = parse_statement(src, &mut parser, hit.span.stop, 16);
        assert!(matches!(next, Err(Miss)));
        assert_eq!(parser.log.checkpoint(), saved);
        assert!(parser.log.token(saved).is_none());
        let IfStatement { yes, .. } = parser.arena.node(hit.id).unwrap().kind else {
            panic!("expected an if statement");
        };
        assert!(matches!(
            parser.arena.node(yes).unwrap().kind,
            IfStatement { .. }
        ));
    }

    #[test]
    fn annotated_const_keeps_the_semicolon_out_of_the_declarations() {
        let src = b" const x: number = y; ";
        let mut parser = Parser::empty(Ts);
        let hit = parse_variable_statement(src, &mut parser, 0, 8)
            .ok()
            .unwrap();
        assert_eq!((hit.span.start, hit.span.stop), (1, 21));
        let VariableStatement { declaration_list } = parser.arena.node(hit.id).unwrap().kind else {
            panic!("expected a variable statement");
        };
        let list = parser.arena.node(declaration_list).unwrap();
        assert_eq!((list.span.start, list.span.stop), (1, 20));
        let VariableDeclarationList { declarations, .. } = &list.kind else {
            panic!("expected a declaration list");
        };
        assert_eq!((declarations.span.start, declarations.span.stop), (6, 20));
        let decl = parser.arena.node(declarations.values[0]).unwrap();
        let VariableDeclaration {
            annotation: Some(ty),
            ..
        } = decl.kind
        else {
            panic!("expected an annotated declaration");
        };
        assert!(matches!(parser.arena.node(ty).unwrap().kind, NumberKeyword));
    }
}
