use super::probe_incremental;
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

const CLAUSE: Rule = Rule::Node(NodeRule::HeritageClause);

fn request(pos: usize, depth: usize) -> Request {
    Request {
        pos,
        depth,
        context: Context::root(),
    }
}

#[test]
fn a_heritage_base_can_already_have_arguments_or_take_the_strict_fallback() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut s = Parser::empty(mode);
        let text = "  extends A<T>, ns.C, B<T> {}";
        let Ok(Value::Node(n)) = probe_incremental(text.as_bytes(), &mut s, request(0, 64), CLAUSE)
        else {
            panic!("expected extends")
        };
        let Kind::HeritageClause(true, ref items) = s.node(n.id).unwrap().kind else {
            panic!("expected a heritage clause")
        };
        assert_eq!((n.span.start, n.span.stop), (2, text.len() - 3));
        assert_eq!(items.span.start, "  extends".len());
        assert_eq!(items.span.stop, n.span.stop);
        assert_eq!(items.values.len(), 3);
        assert!(!items.trailing_comma);
        for id in [&items.values[0], &items.values[2]] {
            let Kind::ExpressionWithTypeArguments(expr, ref types) = s.node(*id).unwrap().kind
            else {
                panic!("expected a single instantiation")
            };
            assert!(matches!(s.node(expr).unwrap().kind, Kind::Identifier));
            assert_eq!(types.values.len(), 1);
        }
        let Kind::HeritageBase(second) = s.node(items.values[1]).unwrap().kind else {
            panic!("expected absent arguments")
        };
        assert!(matches!(
            s.node(second).unwrap().kind,
            Kind::PropertyAccessExpression { .. }
        ));
    }
}

#[test]
fn the_first_element_is_requested_even_for_an_empty_clause() {
    let mut s = Parser::empty(Mode::Ts);
    assert!(matches!(
        probe_incremental(b"extends {}", &mut s, request(0, 1), CLAUSE),
        Err(StageError::Parse(ParseError::Exhausted))
    ));
    for text in ["extends {}", "implements A, {}"] {
        let Ok(Value::Node(n)) = probe_incremental(text.as_bytes(), &mut s, request(0, 64), CLAUSE)
        else {
            panic!("expected a clause in {text}")
        };
        let Kind::HeritageClause(extends, ref bases) = s.node(n.id).unwrap().kind else {
            panic!("expected a clause")
        };
        assert_eq!(extends, text.starts_with("extends"));
        assert_eq!(bases.values.is_empty(), extends);
        assert_eq!(bases.trailing_comma, !extends);
        assert_eq!(n.span.stop, text.len() - 3);
    }
}
