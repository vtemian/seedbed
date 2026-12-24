use super::probe_incremental;
use crate::full::{Context, Kind, NodeId, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

fn property(src: &str, state: &mut Parser) -> NodeId {
    let reply = probe_incremental(
        src.as_bytes(),
        state,
        request(64),
        Rule::Node(NodeRule::PropertyDeclaration),
    );
    let Ok(Value::Node(n)) = reply else {
        panic!("expected a property for {src}")
    };
    assert_eq!(n.span.stop, src.len());
    n.id
}

fn request(depth: usize) -> Request {
    Request {
        pos: 0,
        depth,
        context: Context::root(),
    }
}

#[test]
fn failed_quoted_candidates_leave_the_source_and_log_untouched() {
    for src in ["'x'", "'constructor' : T;", "'constructor'<T>(){}", "x(){}"] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(
                src.as_bytes(),
                &mut s,
                request(64),
                Rule::Node(NodeRule::ConstructorDeclaration),
            ),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
    let mut s = Parser::empty(Mode::Tsx);
    assert!(matches!(
        probe_incremental(
            b"'x' /*",
            &mut s,
            request(64),
            Rule::Node(NodeRule::ConstructorDeclaration),
        ),
        Err(StageError::Parse(ParseError::Lexical(_)))
    ));
}

#[test]
fn validation_uses_the_field_start_or_the_following_token() {
    for (src, expected) in [("  x y", 2), ("x:T\n()", 4), ("x @d y", 2), (" π y", 1)] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(
                src.as_bytes(),
                &mut s,
                request(64),
                Rule::Node(NodeRule::PropertyDeclaration),
            ),
            Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == expected
        ));
    }
}

#[test]
fn question_suppresses_definite_assignment_and_initializer_clears_await_and_yield() {
    let mut s = Parser::empty(Mode::Ts);
    let id = property("x?: T;", &mut s);
    assert!(matches!(
        s.node(id).unwrap().kind,
        Kind::PropertyDeclaration {
            question: Some(_),
            bang: None,
            ty: Some(_),
            ..
        }
    ));
    let mut s = Parser::empty(Mode::Tsx);
    let mut q = request(64);
    q.context.yield_context = true;
    q.context.await_context = true;
    q.context.allow_in = false;
    let Ok(Value::Node(n)) = probe_incremental(
        b"x!:T = a in b;",
        &mut s,
        q,
        Rule::Node(NodeRule::AutoAccessor),
    ) else {
        panic!("expected an initialized auto-accessor")
    };
    let Kind::PropertyDeclaration {
        bang: Some(_),
        init: Some(value),
        ..
    } = s.node(n.id).unwrap().kind
    else {
        panic!("expected assertion and initializer")
    };
    let ctx = s.node(value).unwrap().context;
    assert!(ctx.allow_in && !ctx.yield_context && !ctx.await_context);
}
