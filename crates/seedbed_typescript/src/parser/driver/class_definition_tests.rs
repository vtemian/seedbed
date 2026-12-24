use super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{DelimitedRule, ItemsRule, Mode, NodeRule, ParseError, Rule};

const EXPR: Rule = Rule::Node(NodeRule::ClassExpression);
const DECL: Rule = Rule::Node(NodeRule::ClassDeclaration);
const BODY: Rule = Rule::Delimited(DelimitedRule::ClassBody);

fn request(pos: usize) -> Request {
    Request {
        pos,
        depth: 64,
        context: Context::root(),
    }
}

#[test]
fn a_name_called_implements_needs_a_following_word_to_start_heritage() {
    for mode in [Mode::Ts, Mode::Tsx] {
        for (src, named) in [
            ("class implements {}", true),
            ("class implements /*π*/ I {}", false),
            ("class implements I, J<U> {}", false),
        ] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) = probe_incremental(src.as_bytes(), &mut s, request(0), EXPR)
            else {
                panic!("expected class for {src}");
            };
            assert_eq!(n.span.stop, src.len());
            let Kind::ClassExpression(None, id, None, clauses, body) = &s.node(n.id).unwrap().kind
            else {
                panic!("expected class expression");
            };
            assert_eq!(id.is_some(), named);
            assert_eq!(clauses.is_none(), named);
            assert_eq!(body.span.start, src.len() - 1);
            assert!(body.values.is_empty());
        }
    }
}

#[test]
fn export_affects_only_heritage_and_members() {
    let src = b"class C<T> extends B<T> implements I, J { ; x; }";
    for exported in [None, Some(false), Some(true)] {
        let mut s = Parser::empty(Mode::Ts);
        let mut q = request(0);
        q.context.declaration_export = exported;
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, q, DECL) else {
            panic!("expected declaration");
        };
        let node = s.node(n.id).unwrap();
        assert_eq!(n.span.stop, src.len());
        let Kind::ClassDeclaration(Some(id), Some(ts), Some(clauses), body) = &node.kind else {
            panic!("expected populated fields");
        };
        assert!(!node.context.await_context);
        assert!(!s.node(*id).unwrap().context.await_context);
        assert!(!s.node(ts.values[0]).unwrap().context.await_context);
        assert_eq!(clauses.values.len(), 2);
        assert_eq!(body.values.len(), 2);
        for id in clauses.values.iter().chain(&body.values) {
            assert_eq!(
                s.node(*id).unwrap().context.await_context,
                exported.is_some()
            );
        }
    }
}

#[test]
fn braces_keep_outer_and_inner_ranges_separate() {
    let text = " /*π*/ {; static {} constructor(){} m(){} x; /*π*/ } tail";
    let mut s = Parser::empty(Mode::Tsx);
    let Ok(Value::Delimited(span, members)) =
        probe_incremental(text.as_bytes(), &mut s, request(0), BODY)
    else {
        panic!("expected class members");
    };
    assert_eq!(&text[span.start..=span.start], "{");
    assert_eq!(&text[span.stop..], " tail");
    assert_eq!(members.span.start, span.start + 1);
    assert_eq!(&text[members.span.stop..span.stop], " /*π*/ }");
    assert_eq!(members.values.len(), 5);
    assert!(!members.trailing_comma);
}

#[test]
fn class_expression_commits_the_decorators_only_after_the_keyword() {
    for src in ["p @d class {}", "p @d export default class C {}"] {
        let mut s = Parser::empty(Mode::Ts);
        let Ok(Value::Node(n)) = probe_incremental(src.as_bytes(), &mut s, request(1), EXPR) else {
            panic!("expected decorated class");
        };
        let node = s.node(n.id).unwrap();
        assert_eq!((n.span.start, n.span.stop), (2, src.len()));
        let Kind::ClassExpression(Some(mods), ..) = &node.kind else {
            panic!("expected decorators");
        };
        assert_eq!(mods.span.start, 1);
        assert_eq!(
            node.context.declaration_export,
            src.contains("export").then_some(true)
        );
    }
    let mut s = Parser::empty(Mode::Tsx);
    let src = b"p @d export default x";
    let name = Rule::Node(NodeRule::IdentifierReference);
    assert!(probe_incremental(src, &mut s, request(0), name).is_ok());
    assert!(matches!(
        probe_incremental(src, &mut s, request(1), EXPR),
        Err(StageError::Parse(ParseError::Miss))
    ));
    assert_eq!(s.log.checkpoint(), 1);
    assert!(s.log.token(1).is_none());
}

#[test]
fn pending_member_restores_every_enclosing_prefix() {
    let src = b"p @d class C<T> extends B { x; }";
    let mut s = Parser::empty(Mode::Tsx);
    let name = Rule::Node(NodeRule::IdentifierReference);
    assert!(probe_incremental(src, &mut s, request(0), name).is_ok());
    let mut step = enter(src, &mut s, request(1), EXPR);
    while let Step::Call(target, child, frame) = step {
        let reply = if matches!(target, Rule::Delimited(DelimitedRule::ClassBody)) {
            let Step::Call(Rule::Node(NodeRule::ClassElement), _, inner) =
                enter(src, &mut s, child, target)
            else {
                panic!("expected member")
            };
            let hold = Err(StageError::Pending(Rule::Node(NodeRule::ClassElement)));
            let Step::Done(result) = resume(src, &mut s, inner, hold) else {
                panic!("pending body")
            };
            result
        } else {
            probe_incremental(src, &mut s, child, target)
        };
        step = resume(src, &mut s, frame, reply);
    }
    assert!(matches!(
        step,
        Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::ClassElement))))
    ));
    assert_eq!(s.log.checkpoint(), 1);
    assert!(s.log.token(1).is_none());
}

#[test]
fn lookahead_is_free_and_the_body_spends_its_own_depth() {
    for (src, rule, offset) in [
        ("class C /*x*/ ;", DECL, 14),
        ("class {", EXPR, 7),
        ("{ ;", BODY, 3),
        (r"cl\u0061ss {}", EXPR, 0),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(
            matches!(probe_incremental(src.as_bytes(), &mut s, request(0), rule),
            Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset),
            "{src}"
        );
    }
    for (src, rule) in [("class {}", EXPR), ("class C{}", DECL), ("{}", BODY)] {
        let mut s = Parser::empty(Mode::Tsx);
        let q = Request {
            depth: 1,
            ..request(0)
        };
        assert!(matches!(
            probe_incremental(src.as_bytes(), &mut s, q, rule),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }
    let mut s = Parser::empty(Mode::Ts);
    assert!(matches!(
        probe_incremental(b"class implements /*", &mut s, request(0), DECL),
        Err(StageError::Parse(ParseError::Lexical(_)))
    ));
}

#[test]
fn classes_inside_assignments_now_finish_their_containers() {
    let properties = Rule::Items(ItemsRule::PropertyList);
    let primary = Rule::Node(NodeRule::PrimaryExpression);
    let args = Rule::Delimited(DelimitedRule::Arguments);
    for (text, rule) in [
        ("π [{x:class C{}}]", primary),
        ("π (yield, {x:class C{}})", args),
        ("π key:class C{}", properties),
        ("π ...yield, x=class C{}", properties),
        ("π ...yield, [class C{}]:1", properties),
        ("π ...x as .y, key:class C{}", properties),
        (
            "π new C({x:class C{}})",
            Rule::Node(NodeRule::NewExpression),
        ),
        ("π {k:v=class C{}}", Rule::Node(NodeRule::BindingName)),
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        let mut q = request("π".len());
        q.context.yield_context = true;
        q.context.type_probe = text.contains(".y");
        let stop = match probe_incremental(text.as_bytes(), &mut s, q, rule) {
            Ok(Value::Node(n)) => n.span.stop,
            Ok(Value::Delimited(span, _)) => span.stop,
            Ok(Value::Items(items)) => items.span.stop,
            _ => panic!("missing class in {text}"),
        };
        assert_eq!(stop, text.len(), "{text}");
    }
}
