use super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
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
fn quoted_module_retries_and_global_prefers_a_block() {
    for (text, global, has_block, live) in [
        ("module 'm';", false, false, 3),
        ("module '*.css'", false, false, 2),
        ("module 'm'\n{}", false, true, 4),
        ("global\n{}", true, true, 3),
        ("global;", true, false, 2),
    ] {
        let mut q = request(0);
        q.context.ambient = true;
        let mut s = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(n)) = probe_incremental(text.as_bytes(), &mut s, q, DECLARATION) else {
            panic!("expected ambient module for {text}")
        };
        let item = s.node(n.id).unwrap();
        assert_eq!(item.span.stop, text.len());
        let Kind::ModuleDeclaration {
            name,
            body,
            namespace_keyword: false,
            nested_namespace: false,
            global_augmentation,
        } = item.kind
        else {
            panic!("expected module")
        };
        assert_eq!(global_augmentation, global);
        assert_eq!(body.is_some(), has_block);
        assert!(s.node(name).unwrap().context.ambient);
        assert_eq!(s.log.checkpoint(), live);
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

#[test]
fn declaration_heads_cut_only_after_disambiguation() {
    for (text, offset) in [
        ("namespace 'm' {}", 10),
        ("module M;", 8),
        ("namespace A. {}", 13),
        ("module M{;", 10),
        ("module 'm' x", 11),
        ("m\\u006fdule 'm'", 0),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(
            matches!(
                probe_incremental(text.as_bytes(), &mut s, request(0), DECLARATION),
                Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
            ),
            "{text}"
        );
    }
    for (rule, text) in [
        (NodeRule::NamespaceBody, "module 'm';"),
        (NodeRule::AmbientModule, "module M{}"),
        (NodeRule::GlobalAugmentation, "namespace M{}"),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(text.as_bytes(), &mut s, request(0), Rule::Node(rule)),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
}

#[test]
fn the_alias_spends_depth_before_lexing_the_head() {
    let mut q = request(0);
    let mut s = Parser::empty(Mode::Tsx);
    q.depth = 1;
    assert!(matches!(
        probe_incremental(b"/*", &mut s, q, DECLARATION),
        Err(StageError::Parse(ParseError::Exhausted))
    ));
    q.depth = 2;
    assert!(matches!(
        probe_incremental(b"/*", &mut s, q, DECLARATION),
        Err(StageError::Parse(ParseError::Lexical(_)))
    ));
    assert_eq!(s.log.checkpoint(), 0);
}

#[test]
fn pending_blocks_restore_the_prefix_and_zero_depth_wins() {
    let src = b"; module 'm'{}";
    let mut s = Parser::empty(Mode::Ts);
    let stmt = Rule::Node(NodeRule::EmptyStatement);
    assert!(probe_incremental(src, &mut s, request(0), stmt).is_ok());
    let rule = Rule::Node(NodeRule::AmbientModule);
    let Step::Call(Rule::Node(NodeRule::ModuleBlock), child, frame) =
        enter(src, &mut s, request(1), rule)
    else {
        panic!("expected module block")
    };
    assert_eq!((child.pos, child.depth, s.log.checkpoint()), (12, 63, 3));
    let err = StageError::Pending(Rule::Node(NodeRule::Declaration));
    assert!(matches!(
        resume(src, &mut s, frame, Err(err)),
        Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::Declaration))))
    ));
    assert_eq!(s.log.checkpoint(), 1);
    let mut q = request(1);
    q.depth = 1;
    assert!(matches!(
        probe_incremental(src, &mut s, q, DECLARATION),
        Err(StageError::Parse(ParseError::Exhausted))
    ));
    assert_eq!(s.log.checkpoint(), 1);
}
