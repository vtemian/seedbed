use super::probe_incremental;
use crate::full::{Context, Kind, NodeId, Parsed, Parser, Request, Value};
use crate::{DelimitedRule, Mode, NodeRule, Rule};

fn request(type_probe: bool) -> Request {
    Request {
        pos: 0,
        depth: 64,
        context: Context {
            type_probe,
            ..Context::root()
        },
    }
}

fn probe(text: &str, rule: NodeRule) -> (Parser, Parsed) {
    let mut s = Parser::empty(Mode::Tsx);
    let Ok(Value::Node(n)) =
        probe_incremental(text.as_bytes(), &mut s, request(true), Rule::Node(rule))
    else {
        panic!("expected an ordinary wrapper for {text}")
    };
    assert_eq!((n.span.start, n.span.stop), (0, text.len()), "{text}");
    (s, n)
}

fn missing(s: &Parser, id: NodeId, pos: usize) {
    let n = s.node(id).unwrap();
    assert!(matches!(n.kind, Kind::MissingTypeReference));
    assert_eq!((n.span.start, n.span.stop), (pos, pos));
}

#[test]
fn constraint_and_default_keep_separate_empty_names() {
    let text = "T extends .x = .z";
    let (s, n) = probe(text, NodeRule::TypeParameter);
    let Kind::TypeParameter {
        constraint: Some(bound),
        default_type: Some(default_type),
        expression: None,
        ..
    } = s.node(n.id).unwrap().kind
    else {
        panic!("expected a type constraint followed by a default")
    };
    missing(&s, bound, "T extends".len());
    missing(&s, default_type, "T extends .x =".len());
    assert_eq!(s.log.checkpoint(), 7);
}

#[test]
fn infer_finishes_at_the_cursor_and_rewinds_on_an_outer_question() {
    let text = "infer T extends .x";
    let (s, n) = probe(text, NodeRule::InferType);
    let Kind::InferType(id) = s.node(n.id).unwrap().kind else {
        panic!("expected an inferred parameter")
    };
    let param = s.node(id).unwrap();
    assert_eq!(param.span.stop, text.len());
    let Kind::TypeParameter {
        constraint: Some(bound),
        ..
    } = param.kind
    else {
        panic!("expected an inferred constraint")
    };
    missing(&s, bound, "infer T extends".len());
    for (text, trial) in [
        ("infer T extends .x\n? yes : no", true),
        ("infer T\nextends .x\n? yes : no", false),
    ] {
        let mut state = Parser::empty(Mode::Ts);
        let rule = Rule::Node(NodeRule::InferType);
        let Ok(Value::Node(p)) =
            probe_incremental(text.as_bytes(), &mut state, request(trial), rule)
        else {
            panic!("expected to discard the constraint")
        };
        assert_eq!(p.span.stop, "infer T".len());
        assert_eq!(state.log.checkpoint(), 2);
    }
}

#[test]
fn annotations_advance_beyond_the_empty_type_for_both_parameter_forms() {
    let (s, n) = probe("this: .z", NodeRule::ThisParameter);
    let Kind::ThisParameter { ty: Some(ty), .. } = s.node(n.id).unwrap().kind else {
        panic!("expected this with a type")
    };
    missing(&s, ty, "this:".len());
    for text in ["x: .z", "x: .z = 1"] {
        let (s, n) = probe(text, NodeRule::Parameter);
        let Kind::Parameter {
            ty: Some(ty), init, ..
        } = s.node(n.id).unwrap().kind
        else {
            panic!("expected a typed binding")
        };
        missing(&s, ty, "x:".len());
        assert_eq!(init.is_some(), text.contains('='));
    }
}

#[test]
fn a_discarded_parameter_still_advances_to_the_initializer_and_comma() {
    let text = "(?: .x = 0, y)";
    let mut s = Parser::empty(Mode::Ts);
    let rule = Rule::Delimited(DelimitedRule::ParameterList);
    let Ok(Value::Delimited(span, list)) =
        probe_incremental(text.as_bytes(), &mut s, request(true), rule)
    else {
        panic!("expected the remaining parameters")
    };
    assert_eq!(span.stop, text.len());
    assert_eq!(list.values.len(), 1);
    assert_eq!(
        s.node(list.values[0]).unwrap().span.start,
        text.find('y').unwrap()
    );
}

#[test]
fn import_type_scans_options_and_the_closing_paren_after_the_argument() {
    for text in ["import( .x)", "import( .x, {with:{}}).Q"] {
        let (s, n) = probe(text, NodeRule::ImportType);
        let Kind::ImportType {
            argument,
            attributes,
            qualifier,
            ..
        } = s.node(n.id).unwrap().kind
        else {
            panic!("expected an import type")
        };
        missing(&s, argument, "import(".len());
        assert_eq!(attributes.is_some(), text.contains("with"));
        assert_eq!(qualifier.is_some(), text.ends_with('Q'));
    }
}
