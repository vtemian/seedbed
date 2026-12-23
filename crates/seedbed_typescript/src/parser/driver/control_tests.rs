use super::probe_incremental;
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

fn request(pos: usize) -> Request {
    Request {
        pos,
        depth: 64,
        context: Context::root(),
    }
}

#[test]
fn switch_allows_in_and_preserves_clause_boundaries() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let src = b"switch (a in b) { case c in d: ; default: case 2: break; /* gap */ }";
        let mut s = Parser::empty(mode);
        let mut q = request(0);
        q.context.allow_in = false;
        let Ok(Value::Node(n)) =
            probe_incremental(src, &mut s, q, Rule::Node(NodeRule::SwitchStatement))
        else {
            panic!("expected switch")
        };
        assert_eq!(n.span.stop, src.len());
        let Kind::SwitchStatement(_, body) = s.node(n.id).unwrap().kind else {
            panic!("switch")
        };
        let Kind::CaseBlock(ref clauses) = s.node(body).unwrap().kind else {
            panic!("case block")
        };
        assert_eq!(clauses.span.start, b"switch (a in b) {".len());
        assert_eq!(clauses.span.stop, src.len() - b" /* gap */ }".len());
        assert!(!clauses.trailing_comma);
        let [first, middle, last] = clauses.values.as_slice() else {
            panic!("three clauses")
        };
        let Kind::CaseClause(_, ref xs) = s.node(*first).unwrap().kind else {
            panic!("case")
        };
        assert_eq!(xs.values.len(), 1);
        let Kind::DefaultClause(ref xs) = s.node(*middle).unwrap().kind else {
            panic!("default")
        };
        assert!(xs.values.is_empty());
        assert_eq!(xs.span.start, xs.span.stop);
        assert!(matches!(s.node(*last).unwrap().kind, Kind::CaseClause(..)));
    }
}

#[test]
fn case_lists_need_depth_even_when_both_keywords_miss() {
    let mut s = Parser::empty(Mode::Ts);
    let r = Rule::Node(NodeRule::CaseBlock);
    let mut q = request(0);
    q.depth = 1;
    let src = b"{ /*gap*/ }";
    assert!(matches!(
        probe_incremental(src, &mut s, q, r),
        Err(StageError::Parse(ParseError::Exhausted))
    ));
    q.depth = 2;
    let mut s = Parser::empty(Mode::Ts);
    let Ok(Value::Node(n)) = probe_incremental(src, &mut s, q, r) else {
        panic!("empty list")
    };
    let Kind::CaseBlock(ref xs) = s.node(n.id).unwrap().kind else {
        panic!("case block")
    };
    assert!(xs.values.is_empty());
    assert_eq!((xs.span.start, xs.span.stop), (1, 1));
    assert_eq!(s.log.checkpoint(), 2);
}
