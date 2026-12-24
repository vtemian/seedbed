use super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{DelimitedRule, Mode, NodeRule, ParseError, Rule};

const ALIAS: Rule = Rule::Node(NodeRule::TypeAliasDeclaration);

fn request(probe: bool) -> Request {
    Request {
        pos: 0,
        depth: 64,
        context: Context {
            type_probe: probe,
            ..Context::root()
        },
    }
}

fn read(text: &str, state: &mut Parser, probe: bool) -> Result<Value, StageError> {
    probe_incremental(text.as_bytes(), state, request(probe), ALIAS)
}

#[test]
fn alias_fields_and_statement_terminator() {
    for mode in [Mode::Ts, Mode::Tsx] {
        for text in [
            " type T = intrinsic;",
            " type T = intrinsic.X",
            " type T<A extends number> = A[];",
            " type T<A,> = A | A[] ;",
            " type T<> = string;",
        ] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) = read(text, &mut s, false) else {
                panic!("expected alias for {text}")
            };
            assert_eq!((n.span.start, n.span.stop), (1, text.len()));
            let Kind::TypeAliasDeclaration(id, ref types, ty) = s.node(n.id).unwrap().kind else {
                panic!("expected alias declaration")
            };
            assert!(matches!(s.node(id).unwrap().kind, Kind::Identifier));
            assert_eq!(types.is_some(), text.contains('<'));
            if let Some(items) = types {
                assert_eq!(items.trailing_comma, text.contains(",>"));
                assert_eq!(items.values.is_empty(), text.contains("<>"));
            }
            assert!(s.node(ty).is_some());
        }
    }
}

#[test]
fn only_declaration_dispatch_consumes_modifiers() {
    for text in [
        "declare type X = number",
        "export type X = true",
        "interface X {}",
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            read(text, &mut s, false),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
}

#[test]
fn invalid_heads_and_non_terminators() {
    for (text, offset) in [
        ("type", 4),
        ("type\nX = number", 5),
        ("type /*\n*/ X = number", 11),
        ("type 123=number", 5),
        ("type T : number", 7),
        ("type T=;", 7),
        ("type T=number,", 13),
        ("type T=intrinsic | T", 17),
        (r" t\u0079pe T=number", 1),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(
            matches!(read(text, &mut s, false),
            Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset),
            "{text}"
        );
    }
}

#[test]
fn alias_ends_at_cursor_after_missing_type_and_consumed_dot() {
    for (text, stop) in [
        ("type T= .X;", 11),
        ("type T= .X, U", 10),
        ("type T= .X\nnext", 10),
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(n)) = read(text, &mut s, true) else {
            panic!("expected recovered type alias")
        };
        let Kind::TypeAliasDeclaration(_, None, ty) = s.node(n.id).unwrap().kind else {
            panic!("expected alias declaration")
        };
        assert_eq!(n.span.stop, stop);
        let body = s.node(ty).unwrap();
        assert_eq!((body.span.start, body.span.stop), (7, 7));
        assert!(matches!(body.kind, Kind::MissingTypeReference));
    }
}

#[test]
fn pending_parameters_and_body_restore_the_incoming_tokens() {
    let src = b"type T=number";
    for body in [false, true] {
        let mut s = Parser::empty(Mode::Ts);
        let Step::Call(Rule::Delimited(DelimitedRule::TypeParameters), q, first) =
            enter(src, &mut s, request(false), ALIAS)
        else {
            panic!("expected optional type parameters")
        };
        assert_eq!((q.pos, q.depth, s.log.checkpoint()), (6, 63, 2));
        let frame = if body {
            let miss = Err(StageError::Parse(ParseError::Miss));
            let Step::Call(Rule::Node(NodeRule::TypeAliasBody), child, second) =
                resume(src, &mut s, first, miss)
            else {
                panic!("expected alias body")
            };
            assert_eq!((child.pos, child.depth, s.log.checkpoint()), (7, 63, 3));
            second
        } else {
            first
        };
        let issue = Err(StageError::Pending(Rule::Node(NodeRule::Type)));
        assert!(matches!(
            resume(src, &mut s, frame, issue),
            Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::Type))))
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
}
