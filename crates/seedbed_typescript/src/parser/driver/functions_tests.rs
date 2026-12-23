use super::probe_incremental;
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
    let mut s = Parser::empty(Mode::Ts);
    let mut q = request();
    q.context.declaration_export = Some(false);
    q.context.async_modifier = true;
    let src = b"function* f<T>(x:T):T{}";
    let Ok(Value::Node(n)) = probe_incremental(src, &mut s, q, DECL) else {
        panic!("declaration")
    };
    let Kind::FunctionDeclaration(ref f, Some(body)) = s.node(n.id).unwrap().kind else {
        panic!("body")
    };
    for first in [f.name.unwrap(), f.types.as_ref().unwrap().values[0]] {
        let c = s.node(first).unwrap().context;
        assert!(!c.await_context && !c.yield_context);
    }
    let c = s.node(f.parameters.values[0]).unwrap().context;
    assert!(c.parameter_outer_await && c.await_context && c.yield_context);
    assert!(!s.node(f.result.unwrap()).unwrap().context.await_context);
    let c = s.node(body).unwrap().context;
    assert!(c.await_context && c.yield_context);
    assert!(!c.async_modifier && c.declaration_export.is_none());
    assert!(matches!(
        probe_incremental(b"function(){}", &mut s, q, DECL),
        Err(StageError::Parse(ParseError::SyntaxError { offset: 8 }))
    ));
    q.context.declaration_export = Some(true);
    assert!(probe_incremental(b"function(){}", &mut s, q, DECL).is_ok());
}
