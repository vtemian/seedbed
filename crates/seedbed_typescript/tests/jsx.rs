#[cfg(test)]
mod tests {
    use seedbed_typescript::Mode::{Ts, Tsx};
    use seedbed_typescript::NodeKind::{JsxAttributes, JsxSelfClosingElement};
    use seedbed_typescript::ParseError::{Exhausted, Miss, SyntaxError};
    use seedbed_typescript::{
        Parser, parse_expression, parse_jsx_attribute as attribute,
        parse_jsx_self_closing_element as element,
    };

    #[test]
    fn depth_is_checked_before_the_jsx_mode_guard() {
        let mut p = Parser::empty(Ts);
        assert!(matches!(element(b"<A/>", &mut p, 0, 0), Err(Exhausted)));
        assert!(matches!(attribute(b"x={a}", &mut p, 0, 0), Err(Exhausted)));
        assert!(matches!(element(b"<A/>", &mut p, 0, 1), Err(Miss)));
        assert!(matches!(attribute(b"x={a}", &mut p, 0, 1), Err(Miss)));
        assert_eq!(p.log.checkpoint(), 0);
    }

    #[test]
    fn generic_element_distinguishes_the_attribute_node_and_list_spans() {
        let src = b"<Box<T> x={id<T>(a)} y={2} />";
        let mut p = Parser::empty(Tsx);
        let root = element(src, &mut p, 0, 32).ok().unwrap();
        assert_eq!(root.span.stop, src.len());
        let JsxSelfClosingElement {
            types: Some(types),
            attrs,
            ..
        } = &p.arena.node(root.id).unwrap().kind
        else {
            panic!("expected a generic JSX element");
        };
        assert_eq!((types.span.start, types.span.stop), (5, 6));
        let attrs = p.arena.node(*attrs).unwrap();
        assert_eq!((attrs.span.start, attrs.span.stop), (8, 26));
        let JsxAttributes { properties } = &attrs.kind else {
            panic!("expected JSX attributes");
        };
        assert_eq!((properties.span.start, properties.span.stop), (7, 26));
        assert_eq!(properties.values.len(), 2);
        assert_eq!(p.arena.node(properties.values[0]).unwrap().span.stop, 20);
        assert_eq!(p.arena.node(properties.values[1]).unwrap().span.start, 21);
    }

    #[test]
    fn misses_rewind_but_an_unclosed_call_commits_before_the_suffix_guard() {
        let mut p = Parser::empty(Tsx);
        assert!(p.ident(b"x", 0).is_ok());
        for src in [&b"x a"[..], b"x a={b"] {
            assert!(matches!(attribute(src, &mut p, 1, 32), Err(Miss)));
            assert_eq!(p.log.checkpoint(), 1);
        }
        for src in [&b"x<A x={a"[..], b"x<A/>.x", b"x<A/>()", b"x<A/><T>()"] {
            assert!(matches!(parse_expression(src, &mut p, 1, 32), Err(Miss)));
            assert_eq!(p.log.checkpoint(), 1);
        }
        let call = parse_expression(b"x<A/>(", &mut p, 1, 32);
        assert!(matches!(call, Err(SyntaxError { offset: 6 })));
        assert_eq!(p.log.checkpoint(), 6);
    }
}
