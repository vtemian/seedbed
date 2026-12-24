#[cfg(test)]
mod tests {
    use seedbed_typescript::Mode::{Ts, Tsx};
    use seedbed_typescript::ParseError::{Exhausted, Miss};
    use seedbed_typescript::{
        Goal, Parser, Span, Terminal, TokenKind, arrow_head, call_head, terminal,
    };

    fn bounds(span: Span) -> (usize, usize) {
        (span.start, span.stop)
    }

    #[test]
    fn bare_arrow_type_parameter_is_only_accepted_in_ts() {
        let src = b"<T>(x)=>x";
        let mut ts = Parser::empty(Ts);
        let head = arrow_head(src, &mut ts, 0, 2).ok().unwrap();
        assert!(!head.types.items.trailing_comma);
        assert_eq!(bounds(head.arrow), (6, 8));
        let mut tsx = Parser::empty(Tsx);
        assert!(matches!(arrow_head(src, &mut tsx, 0, 2), Err(Miss)));
        assert_eq!(tsx.log.checkpoint(), 0);
    }

    #[test]
    fn arrow_head_includes_the_arrow_and_stops_before_the_body() {
        let src = b" <T,> (x: T) =>x";
        for mode in [Ts, Tsx] {
            let mut parser = Parser::empty(mode);
            let head = arrow_head(src, &mut parser, 0, 3).ok().unwrap();
            assert_eq!(bounds(head.types.span), (1, 5));
            assert_eq!(bounds(head.types.items.span), (2, 4));
            assert!(head.types.items.trailing_comma);
            assert_eq!(bounds(head.params.span), (6, 12));
            assert_eq!(bounds(head.params.items.span), (7, 11));
            assert_eq!(bounds(head.arrow), (13, 15));
            assert_eq!(parser.log.checkpoint(), 10);
        }
    }

    #[test]
    fn call_head_allows_newlines_with_or_without_type_arguments() {
        for mode in [Ts, Tsx] {
            let mut parser = Parser::empty(mode);
            let plain = call_head(b"f\n(", &mut parser, 1, 1).ok().unwrap();
            assert!(plain.types.is_none());
            assert_eq!(bounds(plain.left), (2, 3));
            let mut parser = Parser::empty(mode);
            let src = b"f\n<A, B<C>>\n(";
            let nested = call_head(src, &mut parser, 1, 4).ok().unwrap();
            let types = nested.types.unwrap();
            assert_eq!(bounds(types.span), (3, 10));
            assert_eq!(types.values.len(), 2);
            assert_eq!(bounds(nested.left), (12, 13));
        }
    }

    #[test]
    fn failed_heads_rewind_to_the_existing_prefix_before_retry() {
        for src in [&b"f<T> /*"[..], b"f<T,>(x) /*", b"f<T,U", b"f<T>;"] {
            let mut parser = Parser::empty(Tsx);
            assert!(parser.ident(src, 0).is_ok());
            assert!(matches!(arrow_head(src, &mut parser, 1, 4), Err(Miss)));
            assert_eq!(parser.log.checkpoint(), 1);
            assert!(matches!(call_head(src, &mut parser, 1, 4), Err(Miss)));
            assert_eq!(parser.log.checkpoint(), 1);
            assert!(parser.log.token(1).is_none());
            let less = Terminal {
                goal: Goal::Normal,
                kind: TokenKind::Less,
            };
            assert!(terminal(src, &mut parser.log, 1, Tsx, less).is_ok());
            assert_eq!(bounds(parser.log.token(0).unwrap().span), (0, 1));
            assert!(matches!(parser.log.token(1).unwrap().goal, Goal::Normal));
            assert_eq!(parser.log.checkpoint(), 2);
        }
    }

    #[test]
    fn exhausted_type_arguments_and_annotations_are_not_misses() {
        let mut parser = Parser::empty(Ts);
        let call = call_head(b"f<T", &mut parser, 1, 1);
        assert!(matches!(call, Err(Exhausted)));
        let mut parser = Parser::empty(Tsx);
        let arrow = arrow_head(b"<T,>(x:T)=>x", &mut parser, 0, 2);
        assert!(matches!(arrow, Err(Exhausted)));
    }
}
