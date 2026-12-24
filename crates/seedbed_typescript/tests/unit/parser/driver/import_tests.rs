use super::{probe_incremental, suspend_declaration};
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

fn request(depth: usize, probe: bool) -> Request {
    Request {
        pos: 0,
        depth,
        context: Context {
            type_probe: probe,
            ..Context::root()
        },
    }
}

const IMPORT: Rule = Rule::Node(NodeRule::ImportType);
const BODY: Rule = Rule::Node(NodeRule::ImportTypeBody);
const OPTIONS: Rule = Rule::Node(NodeRule::ImportTypeAttributes);
const ATTRS: Rule = Rule::Node(NodeRule::ImportAttributes);
const ENTRY: Rule = Rule::Node(NodeRule::AttributeEntry);

#[test]
fn the_options_cursor_is_distinct_from_the_inner_attribute_span() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut s = Parser::empty(mode);
        let src = b" , { with: {x:1,}, }";
        let Ok(Value::At(attrs, stop)) =
            probe_incremental(src, &mut s, request(64, false), OPTIONS)
        else {
            panic!("expected attributes")
        };
        assert_eq!(stop, src.len());
        assert_eq!((attrs.span.start, attrs.span.stop), (11, 17));
        let Kind::ImportAttributes(false, ref xs, false) = s.node(attrs.id).unwrap().kind else {
            panic!("wrong attribute clause")
        };
        assert_eq!((xs.span.start, xs.span.stop), (12, 16));
        assert!(xs.trailing_comma);
        let [id] = xs.values.as_slice() else {
            panic!("expected one attribute")
        };
        assert!(matches!(
            s.node(*id).unwrap().kind,
            Kind::ImportAttribute(..)
        ));
        assert_eq!(s.log.token(s.log.checkpoint() - 1).unwrap().span.stop, stop);
    }
}

#[test]
fn a_probe_can_synthesize_closing_braces_without_recording_them() {
    let src = br", {w\u0069th:{";
    let mut s = Parser::empty(Mode::Ts);
    let Ok(Value::At(value, stop)) = probe_incremental(src, &mut s, request(64, true), OPTIONS)
    else {
        panic!("expected probe recovery")
    };
    assert_eq!(value.span.stop, src.len());
    assert_eq!(stop, src.len());
    assert_eq!(s.log.checkpoint(), 5);
}
#[test]
fn type_arguments_need_no_line_break_and_distinguish_empty_from_absent() {
    for (text, stop, present) in [
        ("import('m')<>", 13, true),
        ("import('m').F\n<T>", 13, false),
        ("import('m').F.<number>", 22, true),
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(n)) =
            probe_incremental(text.as_bytes(), &mut s, request(64, false), BODY)
        else {
            panic!("expected {text}")
        };
        assert_eq!(n.span.stop, stop);
        let Kind::ImportType { ref arguments, .. } = s.node(n.id).unwrap().kind else {
            panic!("expected an import")
        };
        assert_eq!(arguments.is_some(), present);
        if let Some(items) = arguments {
            assert_eq!(items.values.len(), usize::from(text.contains("number")));
        }
    }
}

#[test]
fn committed_errors_preserve_the_diagnostic_byte() {
    for (text, rule, expected) in [
        ("import x", BODY, 7),
        ("import('m').F<number", BODY, 20),
        (", { other: {} }", OPTIONS, 4),
        ("with {}", ATTRS, 5),
        ("key:   ", ENTRY, 4),
        ("key:  ,", ENTRY, 6),
        (r"w\u0069th:{}", ATTRS, 0),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(
            matches!(
                probe_incremental(text.as_bytes(), &mut s, request(64, false), rule),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == expected
            ),
            "{text}"
        );
    }
}

#[test]
fn import_fields_include_legacy_attributes_and_qualified_arguments() {
    let src = b" typeof import('m', {assert: {\n'x': 'y'}}).A.B<number,>";
    let mut s = Parser::empty(Mode::Ts);
    let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(64, false), IMPORT) else {
        panic!("expected typeof import")
    };
    assert_eq!((n.span.start, n.span.stop), (1, src.len()));
    let Kind::TypeOfImport(id) = s.node(n.id).unwrap().kind else {
        panic!("expected a prefixed node")
    };
    let body = s.node(id).unwrap();
    assert_eq!(body.span.start, 8);
    let Kind::ImportType {
        attributes: Some(attrs),
        qualifier: Some(name),
        arguments: Some(ref args),
        ..
    } = body.kind
    else {
        panic!("incomplete import")
    };
    assert!(matches!(
        s.node(name).unwrap().kind,
        Kind::QualifiedName { .. }
    ));
    assert!(matches!(
        s.node(attrs).unwrap().kind,
        Kind::ImportAttributes(true, _, true)
    ));
    assert_eq!(args.values.len(), 1);
    assert!(args.trailing_comma);
}

#[test]
fn speculative_transitions_preserve_depth_and_rollback() {
    let mut s = Parser::empty(Mode::Ts);
    let src = b"id typeof other";
    let name = Rule::Node(NodeRule::IdentifierReference);
    assert!(probe_incremental(src, &mut s, request(1, false), name).is_ok());
    let mut q = request(64, false);
    q.pos = 2;
    assert!(matches!(
        probe_incremental(src, &mut s, q, IMPORT),
        Err(StageError::Parse(ParseError::Miss))
    ));
    assert_eq!(s.log.checkpoint(), 1);
    for (src, rule) in [
        ("other", IMPORT),
        ("import('m')", BODY),
        (", {with:{}}", OPTIONS),
        ("assert:{}", ATTRS),
        ("x:1", ENTRY),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(src.as_bytes(), &mut s, request(1, false), rule),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }
}

#[test]
fn nested_options_rewind_to_the_existing_prefix_when_an_entry_is_pending() {
    let src = b"p typeof import('m', {with:{x:1, y:b=>{class C{}}}})";
    let mut s = Parser::empty(Mode::Tsx);
    let name = Rule::Node(NodeRule::IdentifierReference);
    let mut q = request(64, false);
    assert!(probe_incremental(src, &mut s, q, name).is_ok());
    q.pos = 1;
    assert!(matches!(
        suspend_declaration(src, &mut s, q, IMPORT),
        Err(StageError::Pending(Rule::Node(
            NodeRule::ExportedDeclaration
        )))
    ));
    assert_eq!(s.log.checkpoint(), 1);
    assert_eq!(s.log.token(0).unwrap().span.stop, 1);
    assert!(s.log.token(1).is_none());
}
