use super::probe_incremental;
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

fn read(text: &str, state: &mut Parser, depth: usize, probe: bool) -> Result<Value, StageError> {
    let q = Request {
        pos: 0,
        depth,
        context: Context {
            type_probe: probe,
            ..Context::root()
        },
    };
    probe_incremental(
        text.as_bytes(),
        state,
        q,
        Rule::Node(NodeRule::TypeAliasBody),
    )
}

#[test]
fn intrinsic_peeks_before_validating_escapes() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut s = Parser::empty(mode);
        let Ok(Value::Node(n)) = read(" intrinsic ;", &mut s, 1, false) else {
            panic!("expected intrinsic leaf")
        };
        assert_eq!((n.span.start, n.span.stop, s.log.checkpoint()), (1, 10, 1));
        assert!(matches!(s.node(n.id).unwrap().kind, Kind::IntrinsicKeyword));
        for text in ["intrinsic .X", "intrinsic\n.X", r"intr\u0069nsic.X"] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) = read(text, &mut s, 64, false) else {
                panic!("expected qualified name")
            };
            assert!(matches!(
                s.node(n.id).unwrap().kind,
                Kind::TypeReference(..)
            ));
            assert_eq!(n.span.stop, text.len());
            assert_eq!(s.log.checkpoint(), 3);
        }
    }
}

#[test]
fn intrinsic_escape_and_bad_following_token() {
    for text in [r" intr\u0069nsic", r" intr\u{69}nsic"] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            read(text, &mut s, 1, false),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 1 }))
        ));
        assert_eq!(s.log.checkpoint(), 0);
        let Ok(Value::Node(n)) = read(text, &mut s, 1, true) else {
            panic!("expected intrinsic in type probe")
        };
        assert!(matches!(s.node(n.id).unwrap().kind, Kind::IntrinsicKeyword));
    }
    let mut s = Parser::empty(Mode::Tsx);
    assert!(matches!(
        read(r"intr\u0069nsic /*", &mut s, 1, false),
        Err(StageError::Parse(ParseError::Lexical(_)))
    ));
}

#[test]
fn type_fallback_charges_child_depth_and_retains_cursor() {
    let mut s = Parser::empty(Mode::Ts);
    for text in ["intrinsic.X", "number"] {
        assert!(matches!(
            read(text, &mut s, 1, false),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }
    let Ok(Value::At(n, pos)) = read(" .X;", &mut s, 64, true) else {
        panic!("expected a missing type name with a separate cursor")
    };
    assert_eq!((n.span.start, n.span.stop, pos), (0, 0, 3));
    assert!(matches!(
        s.node(n.id).unwrap().kind,
        Kind::MissingTypeReference
    ));
}
