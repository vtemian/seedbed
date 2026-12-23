use super::probe_incremental;
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

const ELEMENT: Rule = Rule::Node(NodeRule::HeritageElement);

fn request(pos: usize, depth: usize) -> Request {
    Request {
        pos,
        depth,
        context: Context::root(),
    }
}

#[test]
fn heritage_lookahead_spends_depth_only_for_actual_bases() {
    for text in [
        "",
        "#p",
        "@x",
        "{}",
        "{} ;",
        "implements T",
        "implements import('m')",
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(text.as_bytes(), &mut s, request(0, 1), ELEMENT),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
    for text in [
        "A",
        "A<T>",
        "{} {}",
        "{},",
        "implements.X",
        "implements /*",
        "import('m')",
        "{} /*",
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(text.as_bytes(), &mut s, request(0, 1), ELEMENT),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }
    let mut s = Parser::empty(Mode::Ts);
    assert!(matches!(
        probe_incremental(b"/*", &mut s, request(0, 1), ELEMENT),
        Err(StageError::Parse(ParseError::Lexical(_)))
    ));
}

#[test]
fn existing_arguments_do_not_wrap_an_instantiation_twice() {
    for text in ["A<number>,", "A<number> {}", "A\n<number> {}"] {
        let mut s = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(n)) =
            probe_incremental(text.as_bytes(), &mut s, request(0, 64), ELEMENT)
        else {
            panic!("expected a base in {text}")
        };
        let Kind::ExpressionWithTypeArguments(expr, ref types) = s.node(n.id).unwrap().kind else {
            panic!("expected type arguments")
        };
        assert_eq!(n.span.stop, text.find('>').unwrap() + 1);
        assert!(matches!(s.node(expr).unwrap().kind, Kind::Identifier));
        assert_eq!(types.values.len(), 1);
    }
}
