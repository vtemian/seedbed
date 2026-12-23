use super::probe_incremental;
use crate::full::{Context, DeclarationKind, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

fn request() -> Request {
    Request {
        pos: 0,
        depth: 64,
        context: Context::root(),
    }
}

#[test]
fn for_uses_missing_let_list_and_distinguishes_the_of_binding() {
    for (src, expected) in [
        ("for (let of xs);", Some((false, true))),
        ("for (using of xs);", None),
        ("for (using of=0;;);", Some((true, false))),
        ("for (using of: T;;);", Some((true, false))),
        ("for (using of;;);", Some((true, false))),
    ] {
        let rule = Rule::Node(NodeRule::ForStatement);
        let mut s = Parser::empty(Mode::Ts);
        let Ok(Value::Node(p)) = probe_incremental(src.as_bytes(), &mut s, request(), rule) else {
            panic!("expected for loop in {src}")
        };
        assert_eq!(p.span.stop, src.len());
        let id = match s.node(p.id).unwrap().kind {
            Kind::ForOfStatement(None, id, ..) => id,
            Kind::ForStatement(Some(id), None, None, _) => id,
            _ => panic!("unexpected shape"),
        };
        let initial = s.node(id).unwrap();
        let Some((using, missing)) = expected else {
            assert!(matches!(initial.kind, Kind::Identifier));
            assert!(!initial.context.allow_in);
            continue;
        };
        assert!(initial.context.allow_in);
        let Kind::LoopDeclarations(id) = initial.kind else {
            panic!("expected restored declaration list")
        };
        let Kind::VariableDeclarationList(form, items, absent) = &s.node(id).unwrap().kind else {
            panic!("expected declaration list")
        };
        assert_eq!(*absent, missing);
        assert_eq!(matches!(form, DeclarationKind::Using), using);
        for &declaration in &items.values {
            assert!(!s.node(declaration).unwrap().context.allow_in);
        }
    }
}

#[test]
fn header_allows_in_again_after_the_first_separator() {
    for mode in [Mode::Ts, Mode::Tsx] {
        for src in [
            "for (;;);",
            "for (x = (a in b); c in d; u++);",
            "for (let x = c ? a in b : y; x; --x);",
            "for (var k in obj);",
            "for (const x of xs);",
            "for await (await\nusing x of xs);",
        ] {
            let rule = Rule::Node(NodeRule::ForStatement);
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(p)) = probe_incremental(src.as_bytes(), &mut s, request(), rule)
            else {
                panic!("expected for loop in {src}")
            };
            assert_eq!(p.span.stop, src.len());
            match s.node(p.id).unwrap().kind {
                Kind::ForOfStatement(aw, _, value, _) => {
                    assert_eq!(aw.is_some(), src.starts_with("for await"));
                    assert!(s.node(value).unwrap().context.allow_in);
                }
                Kind::ForInStatement(_, keys, _) => assert!(s.node(keys).unwrap().context.allow_in),
                Kind::ForStatement(_, test, _, _) => {
                    if let Some(id) = test {
                        assert!(s.node(id).unwrap().context.allow_in);
                    }
                }
                _ => panic!("unexpected loop"),
            }
        }
    }
}

#[test]
fn malformed_headers_commit_only_after_matching_the_keyword() {
    for (src, offset) in [
        ("for await (x in xs);", 13),
        ("for await (;;);", 11),
        ("for (a b);", 7),
        ("for (a; b);", 9),
        ("for (x of );", 10),
        ("while ();", 7),
        ("do ; if(x);", 5),
        (r"do ; wh\u0069le(x);", 5),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        let rule = Rule::Node(NodeRule::IterationStatement);
        assert!(
            matches!(
                probe_incremental(src.as_bytes(), &mut s, request(), rule),
                Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
            ),
            "{src}"
        );
    }
}

#[test]
fn loop_children_spend_depth() {
    for (src, target) in [
        ("while (x);", NodeRule::WhileStatement),
        ("do ; while(x);", NodeRule::DoStatement),
        ("for (;;);", NodeRule::ForStatement),
        ("for (;;);", NodeRule::IterationStatement),
        ("let a", NodeRule::ForBinding),
        ("x", NodeRule::ForInit),
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(
                src.as_bytes(),
                &mut s,
                Request {
                    depth: 1,
                    ..request()
                },
                Rule::Node(target)
            ),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }
}

#[test]
fn for_initializer_keeps_the_recovered_type_cursor() {
    let mut s = Parser::empty(Mode::Ts);
    let mut q = request();
    q.context.type_probe = true;
    let rule = Rule::Node(NodeRule::ForStatement);
    let src = b"for (x as .y;;);";
    let Ok(Value::Node(p)) = probe_incremental(src, &mut s, q, rule) else {
        panic!("expected recovered initializer")
    };
    let Kind::ForStatement(Some(init), None, None, _) = s.node(p.id).unwrap().kind else {
        panic!("expected ordinary loop")
    };
    assert_eq!(s.node(init).unwrap().span.stop, 9);
    assert_eq!(p.span.stop, src.len());
}
