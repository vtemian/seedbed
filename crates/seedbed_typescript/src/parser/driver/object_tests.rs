use super::probe_incremental;
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, Rule};

fn request() -> Request {
    Request {
        pos: 0,
        depth: 64,
        context: Context::root(),
    }
}

fn read(src: &str, s: &mut Parser, q: Request, rule: NodeRule) -> Result<Value, StageError> {
    probe_incremental(src.as_bytes(), s, q, Rule::Node(rule))
}

#[test]
fn retrying_a_colon_replaces_the_speculative_identifier_trace() {
    for mode in [Mode::Ts, Mode::Tsx] {
        for (src, count) in [(" π:1", 3), (" k?!:1", 5), (" [x]:1", 5), (" 'x':1", 3)] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) = read(src, &mut s, request(), NodeRule::Property) else {
                panic!("expected assigned value")
            };
            assert_eq!((n.span.start, n.span.stop), (1, src.len()));
            assert!(matches!(
                s.node(n.id).unwrap().kind,
                Kind::PropertyAssignment(..)
            ));
            assert_eq!(s.log.checkpoint(), count);
            assert_eq!(s.log.token(count - 1).unwrap().span.stop, src.len());
        }
    }
}

#[test]
fn defaulted_shorthand_consumes_the_cursor_and_assignment_keeps_the_child_end() {
    let mut q = request();
    q.context.type_probe = true;
    q.context.allow_in = false;
    q.context.allow_arrow_return = false;
    let mut s = Parser::empty(Mode::Ts);
    let Ok(Value::Node(n)) = read("π = x as .y", &mut s, q, NodeRule::Property) else {
        panic!("expected shorthand")
    };
    assert_eq!(n.span.stop, "π = x as .y".len());
    let Kind::ShorthandPropertyAssignment(None, _, Some(span), Some(v)) =
        s.node(n.id).unwrap().kind
    else {
        panic!("expected default")
    };
    assert_eq!((span.start, span.stop), (3, 4));
    let child = s.node(v).unwrap();
    assert!(child.context.allow_in && child.context.allow_arrow_return);
    assert!(child.span.stop < n.span.stop);
    let mut s = Parser::empty(Mode::Ts);
    let Ok(Value::At(n, stop)) = read("π : x as .y", &mut s, q, NodeRule::Property) else {
        panic!("expected separate stop")
    };
    assert_eq!(stop, "π : x as .y".len());
    assert_eq!(n.span.stop, child.span.stop);
}

#[test]
fn getters_methods_and_shorthand_names_are_distinct() {
    for src in [
        "get",
        "get(){}",
        "set(){}",
        "set",
        "get k(){}",
        "set k(v){}",
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(n)) = read(src, &mut s, request(), NodeRule::Property) else {
            panic!("expected property")
        };
        let kind = &s.node(n.id).unwrap().kind;
        if src.contains(' ') {
            assert!(matches!(
                kind,
                Kind::ValueGetter(..) | Kind::ValueSetter(..)
            ));
        } else if src.contains('(') {
            assert!(matches!(kind, Kind::MethodDeclaration(..)));
        } else {
            assert!(matches!(
                kind,
                Kind::ShorthandPropertyAssignment(_, _, None, None)
            ));
        }
        assert_eq!(n.span.stop, src.len());
    }
}
