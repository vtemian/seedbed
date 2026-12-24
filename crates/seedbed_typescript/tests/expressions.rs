#[cfg(test)]
mod tests {
    use seedbed_typescript::Mode::{Ts, Tsx};
    use seedbed_typescript::ParseError::{Exhausted, Miss, SyntaxError};
    use seedbed_typescript::{NodeId, NodeKind, Parser, parse_expression};

    #[test]
    fn speculative_type_arguments_spend_depth_without_retaining_tokens() {
        let short = parse_expression(b"f<T", &mut Parser::empty(Ts), 0, 7);
        assert!(matches!(short, Err(Exhausted)));
        for (src, depth) in [(&b"f"[..], 7), (b"f<T", 8)] {
            let mut parser = Parser::empty(Ts);
            let hit = parse_expression(src, &mut parser, 0, depth).ok().unwrap();
            assert_eq!((hit.span.start, hit.span.stop), (0, 1));
            assert_eq!(parser.log.checkpoint(), 1);
        }
    }

    #[test]
    fn generic_arrows_require_a_trailing_comma_in_tsx() {
        let mut tsx = Parser::empty(Tsx);
        let bare = parse_expression(b"<T>(x:T)=>x", &mut tsx, 0, 16);
        assert!(matches!(bare, Err(Miss)));
        assert_eq!(tsx.log.checkpoint(), 0);
        for (mode, src, comma) in [
            (Ts, "<T>(x:T)=>x", false),
            (Ts, "<T,>(x:T)=>x", true),
            (Tsx, "<T,>(x:T)=>x", true),
        ] {
            let mut parser = Parser::empty(mode);
            let hit = parse_expression(src.as_bytes(), &mut parser, 0, 16)
                .ok()
                .unwrap();
            assert_eq!(hit.span.stop, src.len());
            let node = parser.arena.node(hit.id).unwrap();
            assert!(matches!(&node.kind, NodeKind::ArrowFunction { types, .. }
                if types.trailing_comma == comma));
        }
    }

    #[test]
    fn failed_arrow_speculation_restores_the_existing_prefix() {
        let src = b"a <T,>(x:T) /*";
        let mut parser = Parser::empty(Tsx);
        assert!(parser.ident(src, 0).is_ok());
        let result = parse_expression(src, &mut parser, 1, 16);
        assert!(matches!(result, Err(Miss)));
        assert_eq!(parser.log.checkpoint(), 1);
        assert_eq!(parser.log.token(0).unwrap().span.stop, 1);
        assert!(parser.log.token(1).is_none());
    }

    #[test]
    fn cuts_report_the_offset_before_trivia() {
        let cases = [
            ("a >> ;", 4),
            ("f() / ;", 5),
            ("f<T>(1", 6),
            ("<T,>(x:T)=> ;", 11),
        ];
        for (src, expected) in cases {
            let result = parse_expression(src.as_bytes(), &mut Parser::empty(Tsx), 0, 16);
            assert!(
                matches!(result, Err(SyntaxError { offset }) if offset == expected),
                "{src}"
            );
        }
    }

    fn binary(parser: &Parser, id: NodeId) -> (NodeId, &NodeKind, NodeId) {
        let node = parser.arena.node(id).unwrap();
        let NodeKind::BinaryExpression { lhs, op, rhs } = node.kind else {
            panic!("expected binary expression");
        };
        (lhs, &parser.arena.node(op).unwrap().kind, rhs)
    }

    #[test]
    fn shifts_fold_left_and_division_binds_tighter() {
        let mut parser = Parser::empty(Ts);
        let hit = parse_expression(b"a>>b/c>>d", &mut parser, 0, 16)
            .ok()
            .unwrap();
        let (left, outer, _) = binary(&parser, hit.id);
        let (_, inner, middle) = binary(&parser, left);
        let (_, slash, _) = binary(&parser, middle);
        assert!(matches!(inner, NodeKind::GreaterThanGreaterThanToken));
        assert!(matches!(outer, NodeKind::GreaterThanGreaterThanToken));
        assert!(matches!(slash, NodeKind::SlashToken));
    }
}
