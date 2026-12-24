use super::{
    Step, declaration_ahead, enter_plain as enter, probe_incremental, suspend_declaration,
};
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{ItemsRule, Mode, NodeRule, ParseError, Rule};

const LIST: Rule = Rule::Items(ItemsRule::StatementList);
const BLOCK: Rule = Rule::Node(NodeRule::Block);

fn request(pos: usize) -> Request {
    Request {
        pos,
        depth: 64,
        context: Context::root(),
    }
}

#[test]
fn declaration_probe_leaves_the_head_for_the_complete_parser() {
    for text in [
        "@d class C{}",
        "export default class C{}",
        "export type {T};",
        "abstract class A{}",
        "declare namespace N{}",
        "declare type A = B;",
        "interface I{}",
        "async function f(){}",
        "import {k} from 'm'",
        "enum E{}",
        "global {}",
        "module 'x'{}",
    ] {
        let src = text.as_bytes();
        assert!(
            declaration_ahead::ahead_plain(src, Mode::Tsx, request(0)),
            "{text}"
        );
        let mut s = Parser::empty(Mode::Tsx);
        let target = Rule::Node(NodeRule::Declaration);
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(0), target) else {
            panic!("expected a declaration in {text}")
        };
        assert_eq!((n.span.start, n.span.stop), (0, src.len()), "{text}");
        let last = s.log.token(s.log.checkpoint() - 1).unwrap();
        assert_eq!(last.span.stop, src.len(), "{text}");
        let mut s = Parser::empty(Mode::Tsx);
        let mut shallow = request(0);
        shallow.depth = 1;
        assert!(matches!(
            probe_incremental(src, &mut s, shallow, target),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
    for text in [
        "async\nfunction f(){}",
        "export type\nT",
        "interface\nI",
        "module\nM",
        "import(x)",
        "import.meta",
        "type /*",
        "/*",
        "public x",
    ] {
        assert!(
            !declaration_ahead::ahead_plain(text.as_bytes(), Mode::Ts, request(0)),
            "{text}"
        );
    }
}

#[test]
fn statement_lists_stop_before_disallowed_modifier_pairs() {
    let src = b"; return x; /* gap */ public y";
    let mut s = Parser::empty(Mode::Ts);
    let Ok(Value::Items(items)) = probe_incremental(src, &mut s, request(0), LIST) else {
        panic!("expected statement list")
    };
    assert_eq!((items.span.start, items.span.stop), (0, 11));
    assert_eq!(items.values.len(), 2);
    assert!(!items.trailing_comma);
    assert_eq!(s.log.checkpoint(), 4);
    let Ok(Value::Items(items)) = probe_incremental(src, &mut s, request(11), LIST) else {
        panic!("expected zero-length list")
    };
    assert_eq!((items.span.start, items.span.stop), (11, 11));
    assert!(items.values.is_empty());
    assert_eq!(s.log.checkpoint(), 4);
}

#[test]
fn blocks_keep_the_inner_extent_and_peek_without_recording() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut s = Parser::empty(mode);
        let src = b" {\n /*x*/ } y";
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(0), BLOCK) else {
            panic!("expected an empty block")
        };
        assert_eq!((n.span.start, n.span.stop), (1, 11));
        let Kind::Block(ref items, true) = s.node(n.id).unwrap().kind else {
            panic!("expected a multiline block")
        };
        assert_eq!((items.span.start, items.span.stop), (2, 2));
        assert!(items.values.is_empty());
        assert_eq!(s.log.checkpoint(), 2);
        let src = b"{ L: if(x) break L; else return; }";
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(0), BLOCK) else {
            panic!("expected nested statements")
        };
        assert_eq!(n.span.stop, src.len());
        let Kind::Block(ref items, false) = s.node(n.id).unwrap().kind else {
            panic!("expected a single-line block")
        };
        assert_eq!(items.values.len(), 1);
    }
}

#[test]
fn blocks_commit_delimiters_and_reject_following_equal() {
    for (src, offset, live) in [("{ public x", 2, 1), (" {}  = y", 5, 2), ("{;  ", 4, 2)] {
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(src.as_bytes(), &mut s, request(0), BLOCK),
            Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
        ));
        assert_eq!(s.log.checkpoint(), live);
    }
    for (src, live) in [("{/*", 1), ("{} /*", 2)] {
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(src.as_bytes(), &mut s, request(0), BLOCK),
            Err(StageError::Parse(ParseError::Lexical(_)))
        ));
        assert_eq!(s.log.checkpoint(), live);
    }
}

#[test]
fn a_pending_declaration_rewinds_the_whole_block() {
    let src = b"; {; class C{}}";
    let mut s = Parser::empty(Mode::Ts);
    let stmt = Rule::Node(NodeRule::Statement);
    assert!(probe_incremental(src, &mut s, request(0), stmt).is_ok());
    assert!(matches!(
        suspend_declaration(src, &mut s, request(1), BLOCK),
        Err(StageError::Pending(Rule::Node(
            NodeRule::ExportedDeclaration
        )))
    ));
    assert_eq!(s.log.checkpoint(), 1);
    let Step::Call(Rule::Items(ItemsRule::StatementList), child, _) =
        enter(src, &mut s, request(1), BLOCK)
    else {
        panic!("expected a statement list after the opening brace")
    };
    assert_eq!((child.pos, child.depth), (3, 63));
    assert_eq!(s.log.checkpoint(), 2);
}
