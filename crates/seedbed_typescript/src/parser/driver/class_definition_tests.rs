use super::probe_incremental;
use crate::full::{Context, Parser, Request, Value};
use crate::{DelimitedRule, Mode, Rule};

const BODY: Rule = Rule::Delimited(DelimitedRule::ClassBody);

fn request(pos: usize) -> Request {
    Request {
        pos,
        depth: 64,
        context: Context::root(),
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
    assert_eq!(&text[span.start..span.start + 1], "{");
    assert_eq!(&text[span.stop..], " tail");
    assert_eq!(members.span.start, span.start + 1);
    assert_eq!(&text[members.span.stop..span.stop], " /*π*/ }");
    assert_eq!(members.values.len(), 5);
    assert!(!members.trailing_comma);
}
