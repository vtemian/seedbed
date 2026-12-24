use super::{probe_incremental, suspend_declaration};
use crate::full::{Access, Context, Kind, Parser, Request, StageError, Value};
use crate::{DelimitedRule, Mode, NodeRule, ParseError, Rule};

fn request() -> Request {
    Request {
        pos: "π".len(),
        depth: 64,
        context: Context {
            type_probe: true,
            ..Context::root()
        },
    }
}

fn read(src: &str, state: &mut Parser, rule: Rule) -> Result<Value, StageError> {
    probe_incremental(src.as_bytes(), state, request(), rule)
}

#[test]
fn wrappers_keep_the_inner_span_and_forward_the_cursor() {
    for mode in [Mode::Ts, Mode::Tsx] {
        for (rule, src) in [
            (NodeRule::SpreadElement, "π ...x as .y"),
            (NodeRule::Property, "π ...x as .y"),
            (NodeRule::ArrayElement, "π x as .y"),
            (NodeRule::Argument, "π x as .y"),
            (NodeRule::ArrayElement, "π ...x as .y"),
            (NodeRule::Argument, "π ...x as .y"),
            (NodeRule::AttributeEntry, "π k: x as .y"),
            (NodeRule::BindingElement, "π a = x as .y"),
            (NodeRule::BindingProperty, "π a = x as .y"),
            (NodeRule::BindingProperty, "π k: a = x as .y"),
        ] {
            let mut s = Parser::empty(mode);
            let Ok(Value::At(root, cursor)) = read(src, &mut s, Rule::Node(rule)) else {
                panic!("expected a recovered value for {src}")
            };
            let end = src.find(" .y").unwrap();
            assert_eq!((root.span.stop, cursor), (end, src.len()));
            let id = if let Kind::SpreadElement(id)
            | Kind::SpreadAssignment(id)
            | Kind::ImportAttribute(_, id)
            | Kind::BindingElement {
                initializer: Some(id),
                ..
            } = s.node(root.id).unwrap().kind
            {
                id
            } else {
                root.id
            };
            let child = s.node(id).unwrap();
            assert!(matches!(child.kind, Kind::AsExpression(..)));
            assert_eq!(child.span.stop, end);
            assert_eq!(
                s.log.token(s.log.checkpoint() - 1).unwrap().span.stop,
                cursor
            );
        }
    }
}

#[test]
fn a_parameter_ends_at_the_cursor_after_its_initializer() {
    let src = "π a = x as .y";
    let mut s = Parser::empty(Mode::Tsx);
    let Ok(Value::Node(n)) = read(src, &mut s, Rule::Node(NodeRule::Parameter)) else {
        panic!("missing parameter")
    };
    let Kind::Parameter { init: Some(id), .. } = s.node(n.id).unwrap().kind else {
        panic!("missing parameter default")
    };
    assert_eq!(n.span.stop, src.len());
    assert_eq!(s.node(id).unwrap().span.stop, src.find(" .y").unwrap());
}

#[test]
fn a_discarded_parameter_still_advances_to_the_next_name() {
    let src = "π (? = x as .y, z)";
    let mut s = Parser::empty(Mode::Ts);
    let rule = Rule::Delimited(DelimitedRule::ParameterList);
    let Ok(Value::Delimited(span, items)) = read(src, &mut s, rule) else {
        panic!("missing parameter list")
    };
    assert_eq!((span.stop, items.span.stop), (src.len(), src.len() - 1));
    assert_eq!(items.values.len(), 1);
    let z = s.node(items.values[0]).unwrap();
    assert_eq!(z.span.start, src.find('z').unwrap());
}

#[test]
fn separators_follow_the_cursor_and_only_elisions_consume_their_own_comma() {
    for mode in [Mode::Ts, Mode::Tsx] {
        for (rule, src, count) in [
            (NodeRule::ArrayLiteral, "π [x as .y,, ...z as .b]", 3),
            (
                NodeRule::ArrayBindingPattern,
                "π [a = x as .y,, b = z as .b]",
                3,
            ),
            (
                NodeRule::ObjectBindingPattern,
                "π {a = x as .y, k: b = z as .b}",
                2,
            ),
            (
                NodeRule::ImportAttributes,
                "π with: {k: x as .y, j: z as .b}",
                2,
            ),
        ] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) = read(src, &mut s, Rule::Node(rule)) else {
                panic!("missing container for {src}")
            };
            let (Kind::ArrayLiteralExpression(items, _)
            | Kind::ArrayBindingPattern(items)
            | Kind::ObjectBindingPattern(items)
            | Kind::ImportAttributes(_, items, _)) = &s.node(n.id).unwrap().kind
            else {
                panic!("missing list in {src}")
            };
            assert_eq!(n.span.stop, src.len());
            assert_eq!(items.span.stop, src.len() - 1);
            assert!(!items.trailing_comma);
            assert_eq!(items.values.len(), count);
            let first = s.node(items.values[0]).unwrap();
            let last = s.node(items.values[count - 1]).unwrap();
            assert_eq!(first.span.stop, src.find(" .y").unwrap());
            assert_eq!(last.span.stop, src.find(" .b").unwrap());
            if count == 3 {
                let item = s.node(items.values[1]).unwrap();
                assert!(matches!(item.kind, Kind::OmittedExpression));
                assert_eq!(item.span.start, item.span.stop);
            }
        }
    }
}

#[test]
fn argument_lists_keep_the_trailing_comma_after_a_recovered_spread() {
    let src = "π (x as .y, ...z as .b,)";
    let mut s = Parser::empty(Mode::Ts);
    let rule = Rule::Delimited(DelimitedRule::Arguments);
    let Ok(Value::Delimited(span, items)) = read(src, &mut s, rule) else {
        panic!("missing arguments")
    };
    assert_eq!((span.stop, items.span.stop), (src.len(), src.len() - 1));
    assert!(items.trailing_comma);
    assert_eq!(items.values.len(), 2);
    let spread = s.node(items.values[1]).unwrap();
    assert_eq!(spread.span.stop, src.find(" .b").unwrap());
}

#[test]
fn optional_indexes_and_calls_keep_their_own_closing_positions() {
    let src = "π f?.[x as .y](...z as .b)";
    let left = Rule::Node(NodeRule::LeftHandSide);
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut s = Parser::empty(mode);
        let Ok(Value::Node(n)) = read(src, &mut s, left) else {
            panic!("missing optional call")
        };
        let Kind::Optional(base, None, Access::Call(None, args)) = &s.node(n.id).unwrap().kind
        else {
            panic!("missing arguments")
        };
        assert_eq!(n.span.stop, src.len());
        assert_eq!(args.span.stop, src.len() - 1);
        assert_eq!(args.values.len(), 1);
        let spread = s.node(args.values[0]).unwrap();
        assert_eq!(spread.span.stop, src.find(" .b").unwrap());
        let element = s.node(*base).unwrap();
        let Kind::Optional(_, Some(_), Access::Element(index)) = element.kind else {
            panic!("missing optional index")
        };
        assert_eq!(element.span.stop, src.find('(').unwrap());
        assert_eq!(s.node(index).unwrap().span.stop, src.find(" .y").unwrap());
        let saved = s.log.checkpoint();
        assert!(matches!(
            suspend_declaration(
                "π f?.[x as .y](z=>{class C{}})".as_bytes(),
                &mut s,
                request(),
                left,
            ),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(s.log.checkpoint(), saved);
    }
}

#[test]
fn optional_left_hand_sides_keep_assignment_recovery_in_the_raw_tree() {
    let src = "π f?.p = x as .y";
    let rule = Rule::Node(NodeRule::AssignmentExpression);
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut s = Parser::empty(mode);
        let Ok(Value::At(n, stop)) = read(src, &mut s, rule) else {
            panic!("missing assignment")
        };
        let Kind::BinaryExpression(base, _, right) = s.node(n.id).unwrap().kind else {
            panic!("missing binary expression")
        };
        assert!(matches!(s.node(base).unwrap().kind, Kind::Optional(..)));
        assert_eq!((n.span.stop, stop), (src.find(" .y").unwrap(), src.len()));
        assert_eq!(s.node(right).unwrap().span.stop, n.span.stop);
    }
}

#[test]
fn later_failure_uses_the_cursor_and_pending_restores_the_prefix() {
    let array = Rule::Node(NodeRule::ArrayLiteral);
    let mut s = Parser::empty(Mode::Tsx);
    let src = "π [x as .y z]";
    assert!(matches!(
        read(src, &mut s, array),
        Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == "π [x as .y".len()
    ));
    let saved = s.log.checkpoint();
    assert!(matches!(
        suspend_declaration(
            "π [x as .y, z=>{class C{}}]".as_bytes(),
            &mut s,
            request(),
            array,
        ),
        Err(StageError::Pending(Rule::Node(
            NodeRule::ExportedDeclaration
        )))
    ));
    assert_eq!(s.log.checkpoint(), saved);
}
