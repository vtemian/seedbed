use super::probe_incremental;
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

fn request(depth: usize) -> Request {
    Request {
        pos: 0,
        depth,
        context: Context::root(),
    }
}

fn read(src: &str, state: &mut Parser, rule: NodeRule) -> Result<Value, StageError> {
    probe_incremental(src.as_bytes(), state, request(64), Rule::Node(rule))
}

#[test]
fn returning_without_a_value_and_throwing_across_a_line_are_distinct() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut state = Parser::empty(mode);
        let Ok(Value::Node(n)) = read("return\nx", &mut state, NodeRule::ReturnStatement) else {
            panic!("expected bare return")
        };
        assert_eq!(n.span.stop, 6);
        assert!(matches!(
            state.node(n.id).unwrap().kind,
            Kind::ReturnStatement(None)
        ));
        assert_eq!(state.log.checkpoint(), 1);
        let text = " throw /*\n*/ ;x";
        let Ok(Value::Node(n)) = read(text, &mut state, NodeRule::ThrowStatement) else {
            panic!("expected throw recovery")
        };
        assert_eq!((n.span.start, n.span.stop), (1, text.len() - 1));
        let Kind::ThrowStatement(id) = state.node(n.id).unwrap().kind else {
            panic!("expected throw statement")
        };
        let empty = state.node(id).unwrap();
        assert_eq!((empty.span.start, empty.span.stop), (6, 6));
        assert!(matches!(empty.kind, Kind::Identifier));
        assert_eq!(state.log.checkpoint(), 3);
    }
}

#[test]
fn empty_debugger_and_labelled_jumps_keep_their_own_terminators() {
    for (text, rule, stop, count) in [
        (" ; next", NodeRule::EmptyStatement, 2, 1),
        ("debugger\nx", NodeRule::DebuggerStatement, 8, 1),
        ("break L\n;", NodeRule::BreakStatement, 9, 3),
        ("continue\nL", NodeRule::ContinueStatement, 8, 1),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        let Ok(Value::Node(n)) = read(text, &mut s, rule) else {
            panic!("expected {text}")
        };
        assert_eq!(n.span.stop, stop);
        assert_eq!(s.log.checkpoint(), count);
    }
}

#[test]
fn rejected_prefixes_and_labels_leave_all_input_untouched() {
    let mut s = Parser::empty(Mode::Ts);
    for input in [
        "label /*π*/ : a",
        "@d",
        "function f(){}",
        "class C{}",
        "{x}",
        "import x",
    ] {
        assert!(matches!(
            read(input, &mut s, NodeRule::ExpressionStatement),
            Err(StageError::Parse(ParseError::Miss))
        ));
    }
    assert_eq!(s.log.checkpoint(), 0);
}

#[test]
fn a_depth_unit_is_spent_even_when_the_terminator_is_explicit() {
    let mut s = Parser::empty(Mode::Ts);
    let rule = Rule::Node(NodeRule::ReturnStatement);
    assert!(matches!(
        probe_incremental(b"return;", &mut s, request(1), rule),
        Err(StageError::Parse(ParseError::Exhausted))
    ));
    assert!(matches!(
        probe_incremental(b"return;", &mut s, request(2), rule),
        Ok(Value::Node(_))
    ));
    assert!(matches!(
        probe_incremental(b"return", &mut s, request(2), rule),
        Err(StageError::Parse(ParseError::Exhausted))
    ));
}
