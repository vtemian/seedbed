use super::probe_incremental;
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
fn committed_errors_preserve_the_diagnostic_byte() {
    for (text, rule, expected) in [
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
