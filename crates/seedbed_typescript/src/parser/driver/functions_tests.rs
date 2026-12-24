use super::{probe_incremental, suspend_declaration};
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

const EXPR: Rule = Rule::Node(NodeRule::FunctionExpression);
const DECL: Rule = Rule::Node(NodeRule::FunctionDeclaration);

fn request() -> Request {
    Request {
        pos: 0,
        depth: 64,
        context: Context::root(),
    }
}

#[test]
fn function_expression_takes_its_own_name_parameter_and_body_contexts() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut state = Parser::empty(mode);
        for (src, is_async, generator) in [
            (" function f<T,>(x:T):T{return x}", false, false),
            (" function* f<T,>(x:T):T{return x}", false, true),
            (" async function f<T,>(x:T):T{return x}", true, false),
            (" async function* f<T,>(x:T):T{return x}", true, true),
        ] {
            let Ok(Value::Node(n)) = probe_incremental(src.as_bytes(), &mut state, request(), EXPR)
            else {
                panic!("expression {src}")
            };
            assert_eq!((n.span.start, n.span.stop), (1, src.len()));
            let Kind::FunctionExpression(0, kw, ref fields, block) = state.node(n.id).unwrap().kind
            else {
                panic!("function fields")
            };
            assert_eq!(kw.is_some(), is_async);
            assert_eq!(fields.star.is_some(), generator);
            assert!(fields.types.as_ref().unwrap().trailing_comma);
            assert!(fields.result.is_some());
            for id in [fields.name.unwrap(), fields.parameters.values[0], block] {
                let c = state.node(id).unwrap().context;
                assert_eq!((c.await_context, c.yield_context), (is_async, generator));
            }
        }
    }
}

#[test]
fn exported_declarations_await_only_after_type_parameters_and_keep_the_outer_name() {
    let mut state = Parser::empty(Mode::Ts);
    let mut query = request();
    query.context.declaration_export = Some(false);
    query.context.async_modifier = true;
    let src = b"function* f<T>(x:T):T{}";
    let Ok(Value::Node(node)) = probe_incremental(src, &mut state, query, DECL) else {
        panic!("declaration")
    };
    let Kind::FunctionDeclaration(ref fields, Some(body)) = state.node(node.id).unwrap().kind
    else {
        panic!("body")
    };
    for first in [
        fields.name.unwrap(),
        fields.types.as_ref().unwrap().values[0],
    ] {
        let context = state.node(first).unwrap().context;
        assert!(!context.await_context && !context.yield_context);
    }
    let context = state.node(fields.parameters.values[0]).unwrap().context;
    assert!(context.parameter_outer_await && context.await_context && context.yield_context);
    assert!(
        !state
            .node(fields.result.unwrap())
            .unwrap()
            .context
            .await_context
    );
    let context = state.node(body).unwrap().context;
    assert!(context.await_context && context.yield_context);
    assert!(!context.async_modifier && context.declaration_export.is_none());
    assert!(matches!(
        probe_incremental(b"function(){}", &mut state, query, DECL),
        Err(StageError::Parse(ParseError::SyntaxError { offset: 8 }))
    ));
    query.context.declaration_export = Some(true);
    assert!(probe_incremental(b"function(){}", &mut state, query, DECL).is_ok());
}

#[test]
fn only_declarations_terminate_and_a_block_wins_over_line_break_insertion() {
    for (src, stop, has_body) in [
        ("function f()\nx", 12, false),
        ("function f()\n{}", 15, true),
        ("function f();", 13, false),
    ] {
        let mut state = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(n)) = probe_incremental(src.as_bytes(), &mut state, request(), DECL)
        else {
            panic!("declaration {src}")
        };
        let Kind::FunctionDeclaration(_, body) = state.node(n.id).unwrap().kind else {
            panic!("function")
        };
        assert_eq!(n.span.stop, stop);
        assert_eq!(body.is_some(), has_body);
    }
    let mut state = Parser::empty(Mode::Ts);
    assert!(matches!(
        probe_incremental(b"function f();", &mut state, request(), EXPR),
        Err(StageError::Parse(ParseError::SyntaxError { offset: 12 }))
    ));
}

#[test]
fn failed_async_lookahead_is_silent_and_does_not_commit_a_token() {
    let mut state = Parser::empty(Mode::Ts);
    for src in ["async", "async\nfunction f(){}", "async /*", "async x"] {
        assert!(matches!(
            probe_incremental(src.as_bytes(), &mut state, request(), EXPR),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }
    for (src, pos) in [
        ("as\\u0079nc function(){}", 0),
        ("async funct\\u0069on(){}", 6),
    ] {
        assert!(matches!(
            probe_incremental(src.as_bytes(), &mut state, request(), EXPR),
            Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == pos
        ));
    }
}

#[test]
fn pending_nested_declarations_restore_the_prior_prefix_and_depth_is_spent_on_missing_names() {
    let mut state = Parser::empty(Mode::Ts);
    let src = b"x async function* f(){class C{}}";
    let id = Rule::Node(NodeRule::IdentifierReference);
    assert!(probe_incremental(src, &mut state, request(), id).is_ok());
    let mut q = request();
    q.pos = 1;
    assert!(matches!(
        suspend_declaration(src, &mut state, q, EXPR),
        Err(StageError::Pending(Rule::Node(
            NodeRule::ExportedDeclaration
        )))
    ));
    assert_eq!(state.log.checkpoint(), 1);
    q.pos = 0;
    q.depth = 1;
    assert!(matches!(
        probe_incremental(b"function(){}", &mut state, q, EXPR),
        Err(StageError::Parse(ParseError::Exhausted))
    ));
    assert!(matches!(
        probe_incremental(b"function /*", &mut state, q, EXPR),
        Err(StageError::Parse(ParseError::Exhausted))
    ));
    assert!(matches!(
        probe_incremental(b"function /*", &mut state, q, DECL),
        Err(StageError::Parse(ParseError::Lexical(_)))
    ));
}
