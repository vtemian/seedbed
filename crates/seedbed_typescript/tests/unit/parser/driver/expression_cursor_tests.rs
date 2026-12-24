use super::probe_incremental;
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

fn request() -> Request {
    Request {
        pos: 0,
        depth: 64,
        context: Context {
            type_probe: true,
            ..Context::root()
        },
    }
}

fn probe(src: &str, state: &mut Parser, rule: NodeRule) -> Result<Value, StageError> {
    probe_incremental(src.as_bytes(), state, request(), Rule::Node(rule))
}

#[test]
fn assertions_keep_the_type_span_and_consume_the_recovered_name() {
    for mode in [Mode::Ts, Mode::Tsx] {
        for src in ["x as .y", "x satisfies .π", "x as .𐐀"] {
            let mut s = Parser::empty(mode);
            let Ok(Value::At(root, stop)) = probe(src, &mut s, NodeRule::Relational) else {
                panic!("expected an assertion with a recovered type")
            };
            let end = src.find(" .").unwrap();
            assert_eq!((root.span.stop, stop), (end, src.len()));
            let (Kind::AsExpression(_, id) | Kind::SatisfiesExpression(_, id)) =
                s.node(root.id).unwrap().kind
            else {
                panic!("expected assertion")
            };
            let ty = s.node(id).unwrap();
            assert!(matches!(ty.kind, Kind::MissingTypeReference));
            assert_eq!((ty.span.start, ty.span.stop), (end, end));
            assert_eq!(s.log.checkpoint(), 4);
            assert_eq!(s.log.token(3).unwrap().span.stop, stop);
        }
    }
}

#[test]
fn a_new_suffix_replaces_the_gap_but_a_trailing_assertion_keeps_it() {
    for src in [
        "x as .y + z",
        "x as .y == z",
        "x as .y as number",
        "x as .y, z",
        "(x as .y)",
        "`x${x as .y}`",
    ] {
        let mut s = Parser::empty(Mode::Ts);
        let Ok(Value::Node(root)) = probe(src, &mut s, NodeRule::Expression) else {
            panic!("expected a closed expression for {src}")
        };
        assert_eq!(root.span.stop, src.len());
    }
    for src in [
        "x as .y == z as .b",
        "x, z satisfies .b",
        "x => z as .b",
        "(x) => z as .b",
        "(x): .y => z as .b",
        "x = z as .b",
        "x ? z as .y : z as .b",
        "yield z as .b",
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        let Ok(Value::At(root, stop)) = probe(src, &mut s, NodeRule::Expression) else {
            panic!("expected cursor after {src}")
        };
        assert_eq!(
            (root.span.stop, stop),
            (src.rfind(" .").unwrap(), src.len())
        );
    }
}

#[test]
fn closing_tokens_are_read_after_the_recovered_type() {
    for (rule, src) in [
        (NodeRule::ComputedName, "[x as .y]"),
        (NodeRule::TypeAssertion, "< .y>x"),
        (NodeRule::TemplateLiteralType, "`a${ .y}b`"),
        (NodeRule::ArrowFunction, "(x): .y => x"),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        let Ok(Value::Node(root)) = probe(src, &mut s, rule) else {
            panic!("expected closing token in {src}")
        };
        assert_eq!(root.span.stop, src.len());
    }
    let mut s = Parser::empty(Mode::Tsx);
    let Ok(Value::At(index, stop)) = probe("[x as .y]", &mut s, NodeRule::ElementAccess) else {
        panic!("expected index and closing bracket")
    };
    assert_eq!((index.span.stop, stop), (5, 9));
    for (rule, src, offset) in [
        (NodeRule::ComputedName, "[x as .y  )", 8),
        (NodeRule::ElementAccess, "[x as .y  )", 10),
        (NodeRule::TypeAssertion, "< .y  )", 6),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe(src, &mut s, rule),
            Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
        ));
    }
}

#[test]
fn a_possible_arrow_looks_for_the_colon_after_the_whole_body() {
    let mut q = request();
    q.context.allow_arrow_return = false;
    let rule = Rule::Node(NodeRule::ArrowFunction);
    let mut s = Parser::empty(Mode::Ts);
    let src = b"(x): .y => x as .b";
    assert!(matches!(
        probe_incremental(src, &mut s, q, rule),
        Err(StageError::Parse(ParseError::Miss))
    ));
    assert_eq!(s.log.checkpoint(), 0);
    let src = b"(x): .y => x as .b : c";
    let Ok(Value::At(arrow, stop)) = probe_incremental(src, &mut s, q, rule) else {
        panic!("expected arrow ending before the conditional colon")
    };
    let Kind::ParenArrow {
        result: Some(id), ..
    } = s.node(arrow.id).unwrap().kind
    else {
        panic!("expected an annotated arrow")
    };
    let ty = s.node(id).unwrap();
    assert_eq!((ty.span.start, ty.span.stop), (4, 4));
    assert_eq!((arrow.span.stop, stop), (15, 18));
    assert_eq!(src[stop + 1], b':');
}
