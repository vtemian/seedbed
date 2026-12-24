use super::{probe_incremental, suspend_declaration};
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

const ACCESSOR: Rule = Rule::Node(NodeRule::AccessorSignature);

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
    probe_incremental(src.as_bytes(), state, request(0, probe), ACCESSOR)
}

#[test]
fn speculative_heads_leave_bare_names_and_invalid_lookahead_untouched() {
    for src in [
        "get()",
        "set?:T",
        "get: T",
        "set +",
        "/*",
        "get /*",
        "g\\u0065t()",
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            read(src, &mut s, false),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
    let mut s = Parser::empty(Mode::Ts);
    let mut q = request(0, false);
    q.depth = 1;
    assert!(matches!(
        probe_incremental(b"get x()", &mut s, q, ACCESSOR),
        Err(StageError::Parse(ParseError::Exhausted))
    ));
}

#[test]
fn getter_and_setter_keep_names_generics_parameters_and_member_terminators() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut s = Parser::empty(mode);
        let text = "  get /*π*/ [x]<T,>():number;";
        let Ok(Value::Node(n)) = read(text, &mut s, false) else {
            panic!("expected getter")
        };
        assert_eq!((n.span.start, n.span.stop), (2, text.len()));
        let Kind::GetAccessor(key, Some(ref types), ref ps, Some(ty), None) =
            s.node(n.id).unwrap().kind
        else {
            panic!("expected getter fields")
        };
        assert!(matches!(
            s.node(key).unwrap().kind,
            Kind::ComputedPropertyName(_)
        ));
        assert_eq!(types.values.len(), 1);
        assert!(types.trailing_comma);
        assert!(ps.values.is_empty());
        assert_eq!(s.node(ty).unwrap().span.stop, text.len() - 1);
        for src in ["set\n'a'(v),", "set 1n(v),", "set #p(v),", "set new(v),"] {
            let Ok(Value::Node(value)) = read(src, &mut s, false) else {
                panic!("expected setter for {src}")
            };
            let Kind::SetAccessor(_, None, ref args, None, None) = s.node(value.id).unwrap().kind
            else {
                panic!("expected setter fields")
            };
            assert_eq!(args.values.len(), 1);
            assert_eq!(value.span.stop, src.len());
            assert_eq!(
                s.log.token(s.log.checkpoint() - 1).unwrap().span.stop,
                src.len()
            );
        }
    }
}

#[test]
fn accessor_results_require_a_colon_and_stop_at_the_actual_type_cursor() {
    let mut s = Parser::empty(Mode::Ts);
    for (text, probe) in [("get x()\n=> T", false), ("get x() => T", true)] {
        let Ok(Value::Node(n)) = read(text, &mut s, probe) else {
            panic!("expected an implicit terminator")
        };
        assert_eq!(n.span.stop, "get x()".len());
    }
    let text = "g\\u0065t x(): .y;";
    let Ok(Value::Node(n)) = read(text, &mut s, true) else {
        panic!("expected recovered getter")
    };
    let Kind::GetAccessor(_, _, _, Some(id), None) = s.node(n.id).unwrap().kind else {
        panic!("expected a missing type reference")
    };
    let ty = s.node(id).unwrap();
    assert_eq!(ty.span.start, ty.span.stop);
    assert_eq!(ty.span.stop, text.find(" .y").unwrap());
    assert_eq!(n.span.stop, text.len());
}

#[test]
fn committed_failures_retain_exact_offsets() {
    for (src, offset) in [
        (" g\\u0065t x()", 1),
        ("set x /*π*/ :", "set x /*π*/ ".len()),
        ("get x() => T", 8),
        ("set x(v) y:T", 9),
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            read(src, &mut s, false),
            Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
        ));
    }
    assert!(matches!(
        read("set x() /*", &mut Parser::empty(Mode::Ts), false),
        Err(StageError::Parse(ParseError::Lexical(_)))
    ));
}

#[test]
fn body_precedes_newline_termination_and_rolls_back_to_the_outer_checkpoint() {
    for src in [
        "p get x()\n{class C{}}",
        "p set x(v):void {class C{}}",
        "p get [x=>{class C{}}]()",
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        let prefix = Rule::Node(NodeRule::BindingIdentifier);
        assert!(probe_incremental(src.as_bytes(), &mut s, request(0, false), prefix).is_ok());
        assert!(matches!(
            suspend_declaration(src.as_bytes(), &mut s, request(1, false), ACCESSOR),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(s.log.checkpoint(), 1);
        assert_eq!(s.log.token(0).unwrap().span.stop, 1);
    }
}

#[test]
fn ordinary_parameters_clear_the_outer_generator_and_await_flags() {
    let mut s = Parser::empty(Mode::Tsx);
    let mut q = request(0, false);
    q.context.yield_context = true;
    q.context.await_context = true;
    let Ok(Value::Node(n)) = probe_incremental(b"set x(yield, await)", &mut s, q, ACCESSOR) else {
        panic!("expected ordinary parameters")
    };
    let node = s.node(n.id).unwrap();
    assert!(node.context.yield_context && node.context.await_context);
    let Kind::SetAccessor(_, _, ref ps, _, _) = node.kind else {
        panic!("expected setter")
    };
    assert_eq!(ps.values.len(), 2);
    for id in &ps.values {
        let ctx = s.node(*id).unwrap().context;
        assert!(!ctx.yield_context && !ctx.await_context);
        assert!(ctx.parameter_outer_await);
    }
}
