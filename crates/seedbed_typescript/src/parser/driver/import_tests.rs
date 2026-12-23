use super::probe_incremental;
use crate::full::{Context, Parser, Request, StageError};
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

const ATTRS: Rule = Rule::Node(NodeRule::ImportAttributes);
const ENTRY: Rule = Rule::Node(NodeRule::AttributeEntry);

#[test]
fn committed_errors_preserve_the_diagnostic_byte() {
    for (text, rule, expected) in [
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
