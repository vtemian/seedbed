use super::probe_incremental;
use crate::full::{Context, Kind, Parser, Request, Value};
use crate::{Mode, NodeRule, Rule, TokenKind};

fn request(pos: usize) -> Request {
    Request {
        pos,
        depth: 64,
        context: Context {
            type_probe: true,
            ..Context::root()
        },
    }
}

fn probe(s: &mut Parser, text: &str, rule: NodeRule) -> Value {
    let q = request("π".len());
    let result = probe_incremental(text.as_bytes(), s, q, Rule::Node(rule));
    let Ok(value) = result else {
        panic!("probe failed for {text}");
    };
    let end = s.log.token(s.log.checkpoint() - 1).unwrap().span.stop;
    assert_eq!(end, text.len(), "{text}");
    value
}

#[test]
fn wrappers_retain_the_recovered_tree_end_and_forward_the_cursor() {
    for mode in [Mode::Ts, Mode::Tsx] {
        for (rule, text) in [
            (NodeRule::OptionalType, "π .Y"),
            (NodeRule::RestType, "π ... .Y"),
            (NodeRule::TupleElementType, "π ... .Y"),
            (NodeRule::TupleElement, "π x: .Y"),
            (NodeRule::NamedTupleMember, "π ...xs: .Y"),
            (NodeRule::Annotation, "π : .Y"),
            (NodeRule::SignatureReturn, "π => .Y"),
            (NodeRule::ReturnAnnotation, "π : x is .Y"),
            (NodeRule::TypeOrPredicate, "π .Y"),
            (NodeRule::TypeOrPredicate, "π x is .Y"),
            (NodeRule::TypePredicate, "π this is .Y"),
            (NodeRule::AssertsPredicate, "π asserts x is .Y"),
            (NodeRule::FunctionType, "π () => .Y"),
            (NodeRule::ConstructorType, "π abstract new () => .Y"),
        ] {
            let mut s = Parser::empty(mode);
            let Value::At(n, cursor) = probe(&mut s, text, rule) else {
                panic!("lost cursor for {text}");
            };
            let stop = text.len() - " .Y".len();
            assert_eq!((n.span.stop, cursor), (stop, text.len()), "{text}");
            let id = match s.node(n.id).unwrap().kind {
                Kind::RestType(ty)
                | Kind::NamedTupleMember { ty, .. }
                | Kind::TypePredicate { ty: Some(ty), .. }
                | Kind::FunctionType { result: ty, .. }
                | Kind::ConstructorType { result: ty, .. } => ty,
                Kind::MissingTypeReference => n.id,
                _ => panic!("unexpected tree for {text}"),
            };
            let hole = s.node(id).unwrap();
            assert!(matches!(hole.kind, Kind::MissingTypeReference));
            assert_eq!((hole.span.start, hole.span.stop), (stop, stop), "{text}");
        }
    }
}

#[test]
fn delimiters_and_tuple_separators_resume_at_the_cursor() {
    for mode in [Mode::Ts, Mode::Tsx] {
        for text in ["π ( .Y)", "π ( .Y"] {
            let mut s = Parser::empty(mode);
            let Value::Node(n) = probe(&mut s, text, NodeRule::ParenthesizedType) else {
                panic!("expected closed parenthesis for {text}");
            };
            assert_eq!(n.span.stop, text.len());
            let Kind::ParenthesizedType(id) = s.node(n.id).unwrap().kind else {
                panic!("expected group");
            };
            let hole = s.node(id).unwrap();
            assert_eq!(hole.span.stop, "π (".len());
        }
        for text in ["π [x: .Y, number]", "π [... .Y number]", "π [x: .Y, number"] {
            let mut s = Parser::empty(mode);
            let Value::Node(n) = probe(&mut s, text, NodeRule::TupleType) else {
                panic!("expected tuple for {text}");
            };
            assert_eq!(n.span.stop, text.len());
            let Kind::TupleType(ref items) = s.node(n.id).unwrap().kind else {
                panic!("expected tuple");
            };
            let [first, second] = items.values[..] else {
                panic!("expected two elements for {text}");
            };
            assert_eq!(s.node(first).unwrap().span.stop, text.find(" .Y").unwrap());
            assert!(matches!(
                s.node(second).unwrap().kind,
                Kind::KeywordType(TokenKind::KwNumber)
            ));
            assert_eq!(items.span.stop, text.trim_end_matches(']').len());
        }
    }
}
