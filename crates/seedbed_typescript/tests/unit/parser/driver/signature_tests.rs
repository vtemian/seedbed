use super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{DelimitedRule, Mode, NodeRule, ParseError, Rule};

const RULE: Rule = Rule::Node(NodeRule::CallSignature);

fn request(pos: usize, probe: bool) -> Request {
    Request {
        pos,
        depth: 64,
        context: Context {
            type_probe: probe,
            ..Context::root()
        },
    }
}

fn read(src: &str, state: &mut Parser, probe: bool) -> Result<Value, StageError> {
    probe_incremental(src.as_bytes(), state, request(0, probe), RULE)
}

#[test]
fn start_and_stop_follow_written_or_inserted_member_terminators() {
    for mode in [Mode::Ts, Mode::Tsx] {
        for (text, start, stop, count) in [
            ("  ()", 2, 4, 2),
            ("() /* */ }", 0, 2, 2),
            ("()\n()", 0, 2, 2),
            ("()\n,()", 0, 4, 3),
            ("  ( ) ;", 2, 7, 3),
        ] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) = read(text, &mut s, false) else {
                panic!("expected call signature for {text}")
            };
            assert_eq!((n.span.start, n.span.stop), (start, stop));
            let Kind::CallSignature(None, ref params, None) = s.node(n.id).unwrap().kind else {
                panic!("expected a plain signature")
            };
            assert!(params.values.is_empty());
            assert_eq!(s.log.checkpoint(), count);
        }
    }
}

#[test]
fn signatures_keep_optional_type_parameters_and_result() {
    for text in ["  <>(): T;", " <T>(x:T):x is T;", " new\n<T>(x:T): U,"] {
        let mut s = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(n)) = read(text, &mut s, false) else {
            panic!("expected signature for {text}")
        };
        let kind = &s.node(n.id).unwrap().kind;
        let (Kind::CallSignature(Some(types), params, Some(ret))
        | Kind::ConstructSignature(Some(types), params, Some(ret))) = kind
        else {
            panic!("expected written type parameters and return type")
        };
        assert_eq!(
            n.span.start,
            text.find(|c: char| !c.is_whitespace()).unwrap()
        );
        assert_eq!(n.span.stop, text.len());
        assert_eq!(types.values.is_empty(), text.contains("<>"));
        assert_eq!(params.values.is_empty(), text.contains("()"));
        assert!(s.node(*ret).is_some());
        assert_eq!(
            matches!(kind, Kind::ConstructSignature(..)),
            text.contains("new")
        );
    }
}

#[test]
fn construct_lookahead_and_escapes_have_different_commit_points() {
    for text in [
        "new",
        "new:T",
        "new?():T",
        "new <<T>>",
        "new '",
        r"n\u0065w:T",
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            read(text, &mut s, false),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
    for (text, offset) in [
        ("() /* */ ()", 9),
        ("()\n=> T", 3),
        ("<T> name", 4),
        (r"n\u0065w():T", 0),
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            read(text, &mut s, false),
            Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
        ));
    }
}

#[test]
fn probe_recovery_consumes_a_dotted_result_even_before_an_implicit_stop() {
    for (text, end) in [
        ("() tail", 2),
        ("()=> T;", 7),
        ("(): .y rest", 6),
        (r"n\u0065w()", 10),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        let Ok(Value::Node(n)) = read(text, &mut s, true) else {
            panic!("expected a probe signature for {text}")
        };
        assert_eq!(n.span.stop, end);
        if text.contains(".y") {
            let Kind::CallSignature(_, _, Some(id)) = s.node(n.id).unwrap().kind else {
                panic!("expected a recovered result")
            };
            let span = s.node(id).unwrap().span;
            assert_eq!((span.start, span.stop), (3, 3));
        }
    }
}

#[test]
fn pending_after_new_preserves_the_previous_token_prefix() {
    let src = b"x new()";
    let mut s = Parser::empty(Mode::Ts);
    let id = Rule::Node(NodeRule::BindingIdentifier);
    assert!(matches!(
        probe_incremental(src, &mut s, request(0, false), id),
        Ok(Value::Node(_))
    ));
    let Step::Call(rule, q, frame) = enter(src, &mut s, request(1, false), RULE) else {
        panic!("expected optional type parameters")
    };
    assert!(matches!(
        rule,
        Rule::Delimited(DelimitedRule::TypeParameters)
    ));
    assert_eq!((q.pos, q.depth), (5, 63));
    assert_eq!(s.log.checkpoint(), 2);
    assert!(matches!(
        resume(src, &mut s, frame, Err(StageError::Pending(rule))),
        Step::Done(Err(StageError::Pending(Rule::Delimited(
            DelimitedRule::TypeParameters
        ))))
    ));
    assert_eq!(s.log.checkpoint(), 1);
}
