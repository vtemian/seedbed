use super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

const ENUM: Rule = Rule::Node(NodeRule::EnumDeclaration);
const MEMBER: Rule = Rule::Node(NodeRule::EnumMember);

fn request() -> Request {
    Request {
        pos: 0,
        depth: 64,
        context: Context::root(),
    }
}

fn read(text: &str, state: &mut Parser) -> Result<Value, StageError> {
    probe_incremental(text.as_bytes(), state, request(), ENUM)
}

#[test]
fn enum_member_restores_in_only_for_its_initializer() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut s = Parser::empty(mode);
        let mut q = request();
        q.context.allow_in = false;
        for text in ["A, B", "A=x in y, B"] {
            let Ok(Value::Node(n)) = probe_incremental(text.as_bytes(), &mut s, q, MEMBER) else {
                panic!("expected enum member")
            };
            let node = s.node(n.id).unwrap();
            let Kind::EnumMember(key, init) = node.kind else {
                panic!("expected enum member fields")
            };
            assert_eq!(n.span.stop, text.find(',').unwrap());
            assert!(!node.context.allow_in);
            assert!(!s.node(key).unwrap().context.allow_in);
            assert_eq!(init.is_some(), text.contains('='));
            if let Some(value) = init {
                assert!(s.node(value).unwrap().context.allow_in);
            }
        }
    }
}

#[test]
fn enum_member_list_stops_before_right_brace_trivia() {
    for mode in [Mode::Ts, Mode::Tsx] {
        for (text, count, trailing) in [
            ("enum\nE{ /*x*/ };", 0, false),
            ("enum E{ a, 1, if, }", 3, true),
            ("enum E{[k], 2n, 'π', #x=22 /*x*/ }", 4, false),
        ] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) = read(text, &mut s) else {
                panic!("expected enum for {text}")
            };
            assert_eq!(n.span.stop, text.find('}').unwrap() + 1);
            let Kind::EnumDeclaration(id, ref members) = s.node(n.id).unwrap().kind else {
                panic!("expected enum declaration")
            };
            assert!(matches!(s.node(id).unwrap().kind, Kind::Identifier));
            assert_eq!(members.span.start, 7);
            assert_eq!(
                members.span.stop,
                text.find(" /*").unwrap_or(n.span.stop - 2)
            );
            assert_eq!(members.trailing_comma, trailing);
            assert_eq!(members.values.len(), count);
            for &i in &members.values {
                assert!(matches!(s.node(i).unwrap().kind, Kind::EnumMember(..)));
            }
        }
    }
}

#[test]
fn enum_context_changes_only_in_the_member_list() {
    let mut q = request();
    q.context.yield_context = true;
    q.context.await_context = true;
    q.context.allow_in = false;
    let mut s = Parser::empty(Mode::Tsx);
    let src = b"enum E{await=yield,a=x in y}";
    let Ok(Value::Node(n)) = probe_incremental(src, &mut s, q, ENUM) else {
        panic!("expected enum inside async generator")
    };
    let Kind::EnumDeclaration(id, ref members) = s.node(n.id).unwrap().kind else {
        panic!("expected enum declaration")
    };
    for i in [n.id, id] {
        let c = s.node(i).unwrap().context;
        assert!(c.await_context && c.yield_context && !c.allow_in);
    }
    assert_eq!(members.values.len(), 2);
    for &i in &members.values {
        let Kind::EnumMember(key, Some(init)) = s.node(i).unwrap().kind else {
            panic!("expected initialized member")
        };
        for part in [i, key] {
            let c = s.node(part).unwrap().context;
            assert!(!c.await_context && !c.yield_context && !c.allow_in);
        }
        let c = s.node(init).unwrap().context;
        assert!(!c.await_context && !c.yield_context && c.allow_in);
    }
    assert_eq!(n.span.stop, src.len());
}

#[test]
fn initializer_end_uses_the_cursor_before_looking_for_a_comma() {
    let mut q = request();
    q.context.type_probe = true;
    let mut s = Parser::empty(Mode::Ts);
    let text = "enum E{ A=x as .Y, B }";
    let Ok(Value::Node(n)) = probe_incremental(text.as_bytes(), &mut s, q, ENUM) else {
        panic!("expected recovered initializer")
    };
    let Kind::EnumDeclaration(_, ref members) = s.node(n.id).unwrap().kind else {
        panic!("expected enum declaration")
    };
    assert_eq!(members.values.len(), 2);
    let first = s.node(members.values[0]).unwrap();
    let Kind::EnumMember(_, Some(init)) = first.kind else {
        panic!("expected initialized member")
    };
    assert_eq!(s.node(init).unwrap().span.stop, text.find(" .Y").unwrap());
    assert_eq!(first.span.stop, text.find(',').unwrap());
    assert_eq!(n.span.stop, text.len());
}

#[test]
fn syntax_errors_are_committed_after_enum() {
    for (text, offset) in [
        ("enum {}", 5),
        ("enum E ;", 7),
        ("enum E{,}", 7),
        ("enum E{a b}", 9),
        ("enum E{a=}", 9),
        ("enum E{a,  ", 11),
        (r"en\u0075m E {}", 0),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(
            matches!(read(text, &mut s),
            Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset),
            "{text}"
        );
    }
    let mut s = Parser::empty(Mode::Ts);
    assert!(matches!(
        read("enum E{ a = 1 /*", &mut s),
        Err(StageError::Parse(ParseError::Lexical(_)))
    ));
}

#[test]
fn absent_rule_and_outer_modifiers_are_unconsumed() {
    let mut s = Parser::empty(Mode::Ts);
    for text in ["const enum E{}", "declare enum E{}", "type E"] {
        assert!(matches!(
            read(text, &mut s),
            Err(StageError::Parse(ParseError::Miss))
        ));
    }
    assert!(matches!(
        probe_incremental(b",", &mut s, request(), MEMBER),
        Err(StageError::Parse(ParseError::Miss))
    ));
    assert_eq!(s.log.checkpoint(), 0);
}

#[test]
fn pending_initializer_restores_the_declaration_trace() {
    let mut s = Parser::empty(Mode::Tsx);
    let src = b"enum E{ A=1 }";
    let Step::Call(Rule::Node(NodeRule::EnumMember), child, outer) =
        enter(src, &mut s, request(), ENUM)
    else {
        panic!("expected member")
    };
    assert_eq!((child.pos, child.depth, s.log.checkpoint()), (7, 63, 3));
    let Step::Call(Rule::Node(NodeRule::PropertyName), name, key) =
        enter(src, &mut s, child, MEMBER)
    else {
        panic!("expected property name")
    };
    let value = probe_incremental(src, &mut s, name, Rule::Node(NodeRule::PropertyName));
    let Step::Call(Rule::Node(NodeRule::Initializer), init, frame) =
        resume(src, &mut s, key, value)
    else {
        panic!("expected initializer")
    };
    assert_eq!((init.pos, init.depth, s.log.checkpoint()), (9, 62, 4));
    let pending = Err(StageError::Pending(Rule::Node(NodeRule::Block)));
    let Step::Done(reply) = resume(src, &mut s, frame, pending) else {
        panic!("expected pending initializer")
    };
    assert_eq!(s.log.checkpoint(), 3);
    assert!(matches!(
        resume(src, &mut s, outer, reply),
        Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::Block))))
    ));
    assert_eq!(s.log.checkpoint(), 0);
}
