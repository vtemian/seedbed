use super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{DelimitedRule, Mode, NodeRule, ParseError, Rule};

const SIGNATURE: Rule = Rule::Node(NodeRule::IndexSignature);
const PARAMETERS: Rule = Rule::Delimited(DelimitedRule::IndexParameters);

fn request(probe: bool) -> Request {
    Request {
        pos: 0,
        depth: 64,
        context: Context {
            type_probe: probe,
            parameter_outer_await: true,
            ..Context::root()
        },
    }
}

#[test]
fn bracket_lookahead_rejects_computed_keys_without_recording_tokens() {
    for text in [
        "[key]",
        "[x? y : z]",
        "[a + b]",
        "[this]",
        "['k']",
        "[/*",
        "['",
        "[k? '",
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        let step = enter(text.as_bytes(), &mut s, request(false), SIGNATURE);
        assert!(matches!(
            step,
            Step::Done(Err(StageError::Parse(ParseError::Miss)))
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
    for text in [
        "[]",
        "[...k]",
        "[k: T]",
        "[k?]",
        "[k?,]",
        "[k?: T]",
        "[readonly k]",
        "[static,]",
    ] {
        let mut s = Parser::empty(Mode::Ts);
        let step = enter(text.as_bytes(), &mut s, request(false), SIGNATURE);
        assert!(matches!(
            step,
            Step::Call(Rule::Delimited(DelimitedRule::IndexParameters), ..)
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
}

#[test]
fn delimiters_belong_to_the_outer_span_and_terminators_to_the_signature() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let src = b"  [ key: string,  ]: number,";
        let mut s = Parser::empty(mode);
        let Ok(Value::Delimited(span, params)) =
            probe_incremental(src, &mut s, request(false), PARAMETERS)
        else {
            panic!("expected index parameters")
        };
        assert_eq!((span.start, span.stop), (2, 19));
        assert_eq!((params.span.start, params.span.stop), (3, 16));
        assert!(params.trailing_comma);
        let [key] = params.values.as_slice() else {
            panic!("expected one parameter")
        };
        assert!(!s.node(*key).unwrap().context.parameter_outer_await);
        let mut s = Parser::empty(mode);
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(false), SIGNATURE) else {
            panic!("expected index signature")
        };
        assert_eq!((n.span.start, n.span.stop), (2, src.len()));
        let root = s.node(n.id).unwrap();
        assert!(root.context.parameter_outer_await);
        let Kind::IndexSignature(ref args, Some(_)) = root.kind else {
            panic!("expected parameter list and result")
        };
        assert!(args.trailing_comma);
    }
}

#[test]
fn probe_closing_and_annotation_recovery_keep_the_actual_cursor() {
    let mut s = Parser::empty(Mode::Ts);
    let src = b"[k: string /* */ }";
    assert!(matches!(
        probe_incremental(src, &mut s, request(false), PARAMETERS),
        Err(StageError::Parse(ParseError::SyntaxError { offset: 17 }))
    ));
    let mut s = Parser::empty(Mode::Ts);
    let Ok(Value::Delimited(span, ps)) = probe_incremental(src, &mut s, request(true), PARAMETERS)
    else {
        panic!("expected a missing bracket")
    };
    assert_eq!((span.stop, ps.span.stop), (10, 10));
    assert_eq!(s.log.checkpoint(), 4);
    let mut s = Parser::empty(Mode::Tsx);
    let src = b"[k: string]: .y;";
    let Ok(Value::Node(node)) = probe_incremental(src, &mut s, request(true), SIGNATURE) else {
        panic!("expected signature with recovered type")
    };
    assert_eq!(node.span.stop, src.len());
    let Kind::IndexSignature(_, Some(id)) = s.node(node.id).unwrap().kind else {
        panic!("expected a recovered type")
    };
    let ty = s.node(id).unwrap();
    assert_eq!((ty.span.start, ty.span.stop), (12, 12));
}

#[test]
fn rejected_and_pending_parameter_lists_are_committed_after_lookahead() {
    let src = b"[k: string]";
    let mut s = Parser::empty(Mode::Ts);
    let Step::Call(_, _, frame) = enter(src, &mut s, request(false), SIGNATURE) else {
        panic!("expected an index parameter request")
    };
    assert!(matches!(
        resume(src, &mut s, frame, Err(StageError::Parse(ParseError::Miss))),
        Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
            offset: 0
        })))
    ));
    let Step::Call(_, _, frame) = enter(src, &mut s, request(false), SIGNATURE) else {
        panic!("expected an index parameter request")
    };
    assert!(matches!(
        resume(src, &mut s, frame, Err(StageError::Pending(PARAMETERS))),
        Step::Done(Err(StageError::Pending(Rule::Delimited(
            DelimitedRule::IndexParameters
        ))))
    ));
    assert_eq!(s.log.checkpoint(), 0);
}
