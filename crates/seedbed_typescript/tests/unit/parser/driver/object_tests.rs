use super::probe_incremental;
use crate::full::{ClassMemberFlags, Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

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

#[test]
fn class_scope_keeps_async_but_object_members_clear_it() {
    let mut q = request();
    q.context.class_member = Some(ClassMemberFlags {
        is_async: true,
        declared: false,
        accessor: false,
    });
    let mut s = Parser::empty(Mode::Ts);
    assert!(matches!(
        read("m!(){}", &mut s, q, NodeRule::MethodDeclaration),
        Err(StageError::Parse(ParseError::Miss))
    ));
    assert_eq!(s.log.checkpoint(), 0);
    for (src, rule, asynchronous) in [
        ("*m(){}", NodeRule::MethodDeclaration, true),
        ("*m!(){}", NodeRule::Property, false),
        ("async *m(){}", NodeRule::Property, true),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        let Ok(Value::Node(n)) = read(src, &mut s, q, rule) else {
            panic!("expected generator")
        };
        let Kind::MethodDeclaration(_, Some(_), _, ref tail) = s.node(n.id).unwrap().kind else {
            panic!("expected star")
        };
        let body = s.node(tail.body.unwrap()).unwrap();
        assert_eq!(body.context.await_context, asynchronous);
        assert!(body.context.yield_context);
    }
}

#[test]
fn missing_required_children_report_the_committing_position() {
    for (src, offset) in [
        (" g\\u0065t x(){}", 1),
        ("k:", 2),
        ("k=", 2),
        ("'k'", 3),
        ("* ", 1),
        ("get x", 5),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            read(src, &mut s, request(), NodeRule::Property),
            Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
        ));
    }
}

#[test]
fn methods_and_accessors_retain_modifiers_and_rewind_failed_names() {
    for (src, rule) in [
        ("  static get x(){}", NodeRule::GetAccessor),
        ("  public set x(v){}", NodeRule::SetAccessor),
        ("  async *m(){}", NodeRule::MethodDeclaration),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        let Ok(Value::Node(n)) = read(src, &mut s, request(), rule) else {
            panic!("expected a member")
        };
        assert_eq!((n.span.start, n.span.stop), (2, src.len()));
        let kind = &s.node(n.id).unwrap().kind;
        let (Kind::ValueGetter(Some(mods), ..)
        | Kind::ValueSetter(Some(mods), ..)
        | Kind::MethodDeclaration(Some(mods), ..)) = kind
        else {
            panic!("expected modifier list")
        };
        assert_eq!(mods.values.len(), 1);
    }
    let mut s = Parser::empty(Mode::Ts);
    for (src, rule) in [
        ("async m: x", NodeRule::MethodDeclaration),
        ("static get(){}", NodeRule::GetAccessor),
        ("static set(){}", NodeRule::SetAccessor),
    ] {
        assert!(matches!(
            read(src, &mut s, request(), rule),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
}
