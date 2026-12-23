use super::probe_incremental;
use crate::full::{Context, Kind, Parser, Request, Value};
use crate::{Mode, NodeRule, Rule};

const MEMBER: Rule = Rule::Node(NodeRule::EnumMember);

fn request() -> Request {
    Request {
        pos: 0,
        depth: 64,
        context: Context::root(),
    }
}

#[test]
fn enum_member_restores_in_only_for_its_initializer() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut s = Parser::empty(mode);
        let mut q = request();
        q.context.allow_in = false;
        for text in ["A, B", "A=x in y, B"] {
            let Ok(Value::Node(n)) = probe_incremental(text.as_bytes(), &mut s, q, MEMBER) else {
                panic!("expected enum member")
            };
            let node = s.node(n.id).unwrap();
            let Kind::EnumMember(key, init) = node.kind else {
                panic!("expected enum member fields")
            };
            assert_eq!(n.span.stop, text.find(',').unwrap());
            assert!(!node.context.allow_in);
            assert!(!s.node(key).unwrap().context.allow_in);
            assert_eq!(init.is_some(), text.contains('='));
            if let Some(value) = init {
                assert!(s.node(value).unwrap().context.allow_in);
            }
        }
    }
}
