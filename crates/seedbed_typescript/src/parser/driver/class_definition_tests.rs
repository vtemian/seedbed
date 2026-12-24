use super::probe_incremental;
use crate::full::{Context, Kind, Parser, Request, Value};
use crate::{DelimitedRule, Mode, NodeRule, Rule};

const DECL: Rule = Rule::Node(NodeRule::ClassDeclaration);
const BODY: Rule = Rule::Delimited(DelimitedRule::ClassBody);

fn request(pos: usize) -> Request {
    Request {
        pos,
        depth: 64,
        context: Context::root(),
    }
}

#[test]
fn export_affects_only_heritage_and_members() {
    let src = b"class C<T> extends B<T> implements I, J { ; x; }";
    for exported in [None, Some(false), Some(true)] {
        let mut s = Parser::empty(Mode::Ts);
        let mut q = request(0);
        q.context.declaration_export = exported;
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, q, DECL) else {
            panic!("expected declaration");
        };
        let node = s.node(n.id).unwrap();
        assert_eq!(n.span.stop, src.len());
        let Kind::ClassDeclaration(Some(id), Some(ts), Some(clauses), body) = &node.kind else {
            panic!("expected populated fields");
        };
        assert!(!node.context.await_context);
        assert!(!s.node(*id).unwrap().context.await_context);
        assert!(!s.node(ts.values[0]).unwrap().context.await_context);
        assert_eq!(clauses.values.len(), 2);
        assert_eq!(body.values.len(), 2);
        for id in clauses.values.iter().chain(&body.values) {
            assert_eq!(
                s.node(*id).unwrap().context.await_context,
                exported.is_some()
            );
        }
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
