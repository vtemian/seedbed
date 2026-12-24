use super::probe_incremental;
use crate::full::{Context, Kind, NodeId, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

fn request(depth: usize) -> Request {
    Request {
        pos: 0,
        depth,
        context: Context::root(),
    }
}

fn element(src: &str, state: &mut Parser) -> NodeId {
    let reply = probe_incremental(
        src.as_bytes(),
        state,
        request(64),
        Rule::Node(NodeRule::ClassElement),
    );
    let Ok(Value::Node(n)) = reply else {
        panic!("expected a class element for {src}")
    };
    assert_eq!(n.span.stop, src.len());
    n.id
}

#[test]
fn constructors_require_decoded_equality_and_parentheses_after_quotes() {
    for mode in [Mode::Ts, Mode::Tsx] {
        for src in [
            "constructor(){}",
            "'constructor'(){}",
            r"'constr\u0075ctor'(){}",
            r#""constr\u{75}ctor"(){}"#,
            "'constr\\\nuctor'(){}",
        ] {
            let mut s = Parser::empty(mode);
            let id = element(src, &mut s);
            assert!(matches!(s.node(id).unwrap().kind, Kind::Constructor(_)));
        }
        for src in [
            "'constructor'<T>(){}",
            "'Constructor'(){}",
            "'constructorx'(){}",
            "'🍐'(){}",
            "['constructor'](){}",
            "*constructor(){}",
        ] {
            let mut s = Parser::empty(mode);
            let id = element(src, &mut s);
            assert!(matches!(
                s.node(id).unwrap().kind,
                Kind::MethodDeclaration(..)
            ));
        }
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
fn static_block_uses_its_own_scope_and_leaves_static_methods_available() {
    let mut s = Parser::empty(Mode::Ts);
    let id = element("static /*π\n*/ {}", &mut s);
    let Kind::ClassStaticBlockDeclaration(block) = s.node(id).unwrap().kind else {
        panic!("expected a static block")
    };
    assert!(!s.node(id).unwrap().context.await_context);
    assert!(s.node(block).unwrap().context.await_context);
    assert!(!s.node(block).unwrap().context.yield_context);
    assert_eq!(s.log.checkpoint(), 3);
    let mut s = Parser::empty(Mode::Tsx);
    let id = element("static(){}", &mut s);
    assert!(matches!(
        s.node(id).unwrap().kind,
        Kind::MethodDeclaration(..)
    ));
}

#[test]
fn class_modifiers_are_only_committed_once() {
    let mut s = Parser::empty(Mode::Ts);
    let id = element("  public async *m(){}", &mut s);
    let n = s.node(id).unwrap();
    let Kind::ModifiedClassMember(mods, child) = &n.kind else {
        panic!("expected a modified method")
    };
    assert_eq!(n.span.start, 2);
    assert_eq!(mods.values.len(), 2);
    assert_eq!(s.log.checkpoint(), 8);
    let Kind::MethodDeclaration(None, Some(_), _, body) = &s.node(*child).unwrap().kind else {
        panic!("expected a bare generator method")
    };
    let ctx = s.node(body.body.unwrap()).unwrap().context;
    assert!(ctx.yield_context && ctx.await_context);
    let mut s = Parser::empty(Mode::Tsx);
    let id = element("declare value:T;", &mut s);
    assert!(s.node(id).unwrap().context.ambient);
    let mut s = Parser::empty(Mode::Tsx);
    let id = element("accessor #x = 0;", &mut s);
    let Kind::ModifiedClassMember(_, child) = s.node(id).unwrap().kind else {
        panic!("expected an auto-accessor")
    };
    let n = s.node(child).unwrap();
    assert!(n.context.class_member.unwrap().accessor);
    assert!(matches!(
        n.kind,
        Kind::PropertyDeclaration { init: Some(_), .. }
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
                Rule::Node(NodeRule::ClassElement),
            ),
            Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == expected
        ));
    }
}

#[test]
fn question_suppresses_definite_assignment_and_initializer_clears_await_and_yield() {
    let mut s = Parser::empty(Mode::Ts);
    let id = element("x?: T;", &mut s);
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

#[test]
fn misses_rewind_groups_and_forwarding_spends_depth() {
    for (src, mode) in [("}", Mode::Ts), ("public ...", Mode::Tsx)] {
        let mut s = Parser::empty(mode);
        assert!(matches!(
            probe_incremental(
                src.as_bytes(),
                &mut s,
                request(64),
                Rule::Node(NodeRule::ClassElement),
            ),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
    for depth in [1, 2] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(
                b"/*",
                &mut s,
                request(depth),
                Rule::Node(NodeRule::AutoAccessor),
            ),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }
}
