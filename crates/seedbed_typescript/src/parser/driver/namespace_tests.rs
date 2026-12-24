use super::probe_incremental;
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

const DECLARATION: Rule = Rule::Node(NodeRule::ModuleDeclaration);

fn request(pos: usize) -> Request {
    Request {
        pos,
        depth: 64,
        context: Context::root(),
    }
}

#[test]
fn dotted_names_wrap_the_block_inside_out() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let src = b"namespace A. B.default {;}";
        let mut s = Parser::empty(mode);
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(0), DECLARATION) else {
            panic!("expected namespace")
        };
        let mut id = n.id;
        for (start, name_start, nested) in [(0, 10, false), (13, 13, true), (15, 15, true)] {
            let item = s.node(id).unwrap();
            assert_eq!((item.span.start, item.span.stop), (start, src.len()));
            let Kind::ModuleDeclaration {
                name,
                body: Some(next),
                namespace_keyword: true,
                nested_namespace,
                global_augmentation: false,
            } = item.kind
            else {
                panic!("expected module declaration")
            };
            assert_eq!(s.node(name).unwrap().span.start, name_start);
            assert_eq!(nested_namespace, nested);
            id = next;
        }
        let Kind::ModuleBlock(ref items) = s.node(id).unwrap().kind else {
            panic!("expected module block")
        };
        assert_eq!((items.span.start, items.span.stop), (24, 25));
        assert_eq!(items.values.len(), 1);
        assert_eq!(s.log.checkpoint(), 9);
    }
}

#[test]
fn module_blocks_do_not_consume_or_validate_the_following_token() {
    for text in ["{}=x", "{}/*"] {
        let mut s = Parser::empty(Mode::Ts);
        let rule = Rule::Node(NodeRule::ModuleBlock);
        let Ok(Value::Node(n)) = probe_incremental(text.as_bytes(), &mut s, request(0), rule)
        else {
            panic!("expected block")
        };
        assert_eq!(n.span.stop, 2);
        assert_eq!(s.log.checkpoint(), 2);
    }
}
