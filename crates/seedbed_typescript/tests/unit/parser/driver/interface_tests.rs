use super::{probe_incremental, suspend_declaration};
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

const DECLARATION: Rule = Rule::Node(NodeRule::InterfaceDeclaration);

fn request(pos: usize, depth: usize) -> Request {
    Request {
        pos,
        depth,
        context: Context::root(),
    }
}

#[test]
fn raw_clauses_retain_empty_repeated_and_implements_lists() {
    let mut s = Parser::empty(Mode::Tsx);
    for text in [
        "interface I extends {}",
        "interface I implements {}",
        "interface I extends A, {}",
    ] {
        let Ok(Value::Node(n)) =
            probe_incremental(text.as_bytes(), &mut s, request(0, 64), DECLARATION)
        else {
            panic!("expected {text}")
        };
        let Kind::InterfaceDeclaration(_, None, Some(ref clauses), ref body) =
            s.node(n.id).unwrap().kind
        else {
            panic!("expected a clause and no parameters")
        };
        assert_eq!(n.span.stop, text.len());
        assert!(body.values.is_empty());
        assert_eq!(clauses.values.len(), 1);
        let Kind::HeritageClause(extends, ref bases) = s.node(clauses.values[0]).unwrap().kind
        else {
            panic!("expected bases")
        };
        assert_eq!(extends, text.contains("extends"));
        assert_eq!(bases.values.is_empty(), !text.contains(','));
        assert_eq!(bases.trailing_comma, text.contains(','));
    }
    let text = " /*π*/ interface 𐐀<T,> extends A<T> extends B implements C { get x():T; f():T }";
    let Ok(Value::Node(n)) =
        probe_incremental(text.as_bytes(), &mut s, request(0, 64), DECLARATION)
    else {
        panic!("expected an interface")
    };
    let Kind::InterfaceDeclaration(_, Some(ref types), Some(ref bases), ref ms) =
        s.node(n.id).unwrap().kind
    else {
        panic!("expected complete interface fields")
    };
    assert_eq!((n.span.start, n.span.stop), (" /*π*/ ".len(), text.len()));
    assert!(types.trailing_comma);
    assert_eq!(bases.values.len(), 3);
    assert!(!bases.trailing_comma);
    assert_eq!(ms.values.len(), 2);
    assert_eq!(ms.span.start, text.find('{').unwrap() + 1);
    assert_eq!(ms.span.stop, text.len() - 2);
}

#[test]
fn required_braces_stay_strict_in_probe_mode() {
    for probe in [false, true] {
        for (text, offset) in [
            ("interface I   ;", "interface I   ".len()),
            ("interface I{", "interface I{".len()),
            ("interface I { /*π*/ ]", "interface I { /*π*/ ".len()),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            let mut q = request(0, 64);
            q.context.type_probe = probe;
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, q, DECLARATION),
                Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
            ));
        }
    }
}

#[test]
fn class_expressions_finish_inside_heritage_clauses() {
    for text in [
        "p interface I extends {x:class C{}}, A {}",
        "p interface I extends A, B extends {x:class C{}} {}",
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        let prefix = Rule::Node(NodeRule::BindingIdentifier);
        assert!(probe_incremental(text.as_bytes(), &mut s, request(0, 1), prefix).is_ok());
        assert!(matches!(
            probe_incremental(text.as_bytes(), &mut s, request(1, 64), DECLARATION),
            Ok(Value::Node(n)) if n.span.stop == text.len()
        ));
        assert_eq!(s.log.token(0).unwrap().span.stop, 1);
    }
}

#[test]
fn pending_children_restore_the_prior_token_prefix() {
    let src = b"p interface I<T> extends A<T> { get x(){class C{}} }";
    let mut s = Parser::empty(Mode::Tsx);
    let prefix = Rule::Node(NodeRule::BindingIdentifier);
    assert!(probe_incremental(src, &mut s, request(0, 1), prefix).is_ok());
    assert!(matches!(
        suspend_declaration(src, &mut s, request(1, 64), DECLARATION),
        Err(StageError::Pending(Rule::Node(
            NodeRule::ExportedDeclaration
        )))
    ));
    assert_eq!(s.log.checkpoint(), 1);
    assert_eq!(s.log.token(0).unwrap().span.stop, 1);
}

#[test]
fn escaped_keywords_and_newline_names_use_the_direct_rule_context() {
    for text in ["interf\\u0061ce I {}", "interface I ext\\u0065nds A {}"] {
        let mut s = Parser::empty(Mode::Tsx);
        let mut q = request(0, 64);
        assert!(matches!(
            probe_incremental(text.as_bytes(), &mut s, q, DECLARATION),
            Err(StageError::Parse(ParseError::SyntaxError { .. }))
        ));
        q.context.type_probe = true;
        assert!(matches!(
            probe_incremental(text.as_bytes(), &mut s, q, DECLARATION),
            Ok(Value::Node(n)) if n.span.stop == text.len()
        ));
    }
    let mut s = Parser::empty(Mode::Ts);
    assert!(matches!(
        probe_incremental(b"interface\nI{}", &mut s, request(0, 64), DECLARATION),
        Ok(Value::Node(_))
    ));
}
