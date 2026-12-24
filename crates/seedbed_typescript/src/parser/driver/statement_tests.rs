use super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

#[test]
fn labels_rewind_the_identifier_when_the_colon_is_absent() {
    let mut s = Parser::empty(Mode::Ts);
    assert!(read(";", &mut s, NodeRule::EmptyStatement).is_ok());
    assert!(matches!(
        read("outer + x;", &mut s, NodeRule::LabelledStatement),
        Err(StageError::Parse(ParseError::Miss))
    ));
    assert_eq!(s.log.checkpoint(), 1);
    let Ok(Value::Node(n)) = read("outer\n: ;", &mut s, NodeRule::LabelledStatement) else {
        panic!("expected label separated from its colon")
    };
    assert_eq!(s.log.checkpoint(), 4);
    let Kind::LabeledStatement(label, body) = s.node(n.id).unwrap().kind else {
        panic!("expected label and statement")
    };
    assert!(matches!(s.node(label).unwrap().kind, Kind::Identifier));
    assert!(matches!(s.node(body).unwrap().kind, Kind::EmptyStatement));
}

#[test]
fn only_the_with_body_inherits_the_with_flag() {
    let mut s = Parser::empty(Mode::Tsx);
    let Ok(Value::Node(n)) = read("with (a in b);", &mut s, NodeRule::WithStatement) else {
        panic!("expected with statement")
    };
    let outer = s.node(n.id).unwrap();
    let Kind::WithStatement(test, body) = outer.kind else {
        panic!("expected expression and body")
    };
    assert!(!outer.context.in_with_statement);
    assert!(!s.node(test).unwrap().context.in_with_statement);
    assert!(s.node(body).unwrap().context.in_with_statement);
}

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
fn expressions_restore_in_then_publish_in_the_original_context() {
    for (text, rule) in [
        ("return x in y;", NodeRule::ReturnStatement),
        ("throw x in y;", NodeRule::ThrowStatement),
        ("x in y;", NodeRule::ExpressionStatement),
        ("if (x in y) ; else ;", NodeRule::IfStatement),
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        let mut q = request(64);
        q.context.allow_in = false;
        let Ok(Value::Node(n)) = probe_incremental(text.as_bytes(), &mut s, q, Rule::Node(rule))
        else {
            panic!("expected {text}")
        };
        assert_eq!(n.span.stop, text.len());
        let outer = s.node(n.id).unwrap();
        assert!(!outer.context.allow_in);
        let child = if let Kind::IfStatement(test, yes, Some(no)) = outer.kind {
            assert!(matches!(s.node(yes).unwrap().kind, Kind::EmptyStatement));
            assert!(matches!(s.node(no).unwrap().kind, Kind::EmptyStatement));
            test
        } else {
            let (Kind::ReturnStatement(Some(id))
            | Kind::ThrowStatement(id)
            | Kind::ExpressionStatement(id)) = outer.kind
            else {
                panic!("expected statement expression")
            };
            id
        };
        assert!(s.node(child).unwrap().context.allow_in);
    }
}

#[test]
fn no_same_line_operand_is_an_error_for_throw() {
    for (text, rule, offset) in [
        ("throw", NodeRule::ThrowStatement, 5),
        ("throw ;", NodeRule::ThrowStatement, 6),
        ("return )", NodeRule::ReturnStatement, 7),
        ("if  x", NodeRule::IfStatement, 4),
        ("if (x {}", NodeRule::IfStatement, 6),
        ("r\\u0065turn;", NodeRule::ReturnStatement, 0),
        ("if(x); el\\u0073e;", NodeRule::IfStatement, 7),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(
            matches!(
                read(text, &mut s, rule),
                Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
            ),
            "{text}"
        );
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
fn first_failed_child_rolls_back_over_the_keyword_and_parentheses() {
    for (src, rule) in [
        ("return x;", NodeRule::ReturnStatement),
        ("throw x;", NodeRule::ThrowStatement),
        ("if (x);", NodeRule::IfStatement),
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        assert!(read(";", &mut s, NodeRule::EmptyStatement).is_ok());
        let Step::Call(Rule::Node(NodeRule::Expression), q, frame) =
            enter(src.as_bytes(), &mut s, request(2), Rule::Node(rule))
        else {
            panic!("expected expression request")
        };
        assert_eq!(q.depth, 1);
        assert!(q.context.allow_in);
        let pending = Err(StageError::Pending(Rule::Node(NodeRule::JsxFragment)));
        assert!(matches!(
            resume(src.as_bytes(), &mut s, frame, pending),
            Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::JsxFragment))))
        ));
        assert_eq!(s.log.checkpoint(), 1);
    }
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
