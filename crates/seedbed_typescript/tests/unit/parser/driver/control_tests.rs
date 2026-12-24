use super::{probe_incremental, suspend_declaration};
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

#[test]
fn handlers_keep_the_binding_and_return_the_final_block() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut s = Parser::empty(mode);
        let src = b"try{} catch(e: number){} finally{;}";
        let r = Rule::Node(NodeRule::TryStatement);
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(0), r) else {
            panic!("try")
        };
        let Kind::TryStatement(_, Some(handler), Some(last)) = s.node(n.id).unwrap().kind else {
            panic!("both handlers")
        };
        let Kind::CatchClause(Some(binding), _) = s.node(handler).unwrap().kind else {
            panic!("catch binding")
        };
        assert!(matches!(
            s.node(binding).unwrap().kind,
            Kind::VariableDeclaration {
                bang: None,
                ty: Some(_),
                init: None,
                ..
            }
        ));
        let block = s.node(last).unwrap();
        assert_eq!(block.span.start, src.len() - 3);
        assert!(matches!(block.kind, Kind::Block(..)));
        for src in ["try{} catch {}", "try{} catch({x}){}", "try{} finally {}"] {
            let mut s = Parser::empty(mode);
            assert!(
                probe_incremental(src.as_bytes(), &mut s, request(0), r).is_ok(),
                "{src}"
            );
        }
    }
}

#[test]
fn finally_includes_its_keyword_only_in_the_trace() {
    let mut s = Parser::empty(Mode::Ts);
    let src = b"finally /*gap*/ {}";
    let r = Rule::Node(NodeRule::FinallyClause);
    let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(0), r) else {
        panic!("finally")
    };
    assert_eq!((n.span.start, n.span.stop), (src.len() - 2, src.len()));
    assert_eq!(s.log.checkpoint(), 3);
}

#[test]
fn switch_and_try_commit_missing_operands_delimiters_and_handlers() {
    for (rule, text, offset) in [
        (NodeRule::CaseClause, "case :", 5),
        (NodeRule::CaseClause, "case x }", 7),
        (NodeRule::DefaultClause, "default:", 8),
        (NodeRule::CaseBlock, "{ ; }", 2),
        (NodeRule::SwitchStatement, "switch(x) ;", 10),
        (NodeRule::TryStatement, "try {} /*π*/ ;", 14),
        (NodeRule::CatchClause, "catch () {}", 7),
        (NodeRule::CatchClause, "catch (e!) {}", 8),
        (NodeRule::FinallyClause, "finally ;", 8),
    ] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(
            matches!(
                probe_incremental(text.as_bytes(), &mut s, request(0), Rule::Node(rule)),
                Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
            ),
            "{text}"
        );
    }
    for (rule, text) in [
        (NodeRule::CaseClause, "case x: /*"),
        (NodeRule::TryStatement, "try{} catch{} /*"),
        (NodeRule::CatchClause, "catch /*"),
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        assert!(
            matches!(
                probe_incremental(text.as_bytes(), &mut s, request(0), Rule::Node(rule)),
                Err(StageError::Parse(ParseError::Lexical(_)))
            ),
            "{text}"
        );
    }
}

#[test]
fn pending_clauses_and_handlers_restore_the_callers_prefix() {
    for (rule, text) in [
        (
            NodeRule::SwitchStatement,
            "; switch(x){case 0: ; default: class C{}}",
        ),
        (NodeRule::TryStatement, "; try{} catch(e) {class C{}}"),
        (
            NodeRule::TryStatement,
            "; try{} catch{} finally {class C{}}",
        ),
    ] {
        let src = text.as_bytes();
        let mut s = Parser::empty(Mode::Ts);
        let stmt = Rule::Node(NodeRule::Statement);
        assert!(probe_incremental(src, &mut s, request(0), stmt).is_ok());
        assert!(
            matches!(
                suspend_declaration(src, &mut s, request(1), Rule::Node(rule)),
                Err(StageError::Pending(Rule::Node(
                    NodeRule::ExportedDeclaration
                )))
            ),
            "{text}"
        );
        assert_eq!(s.log.checkpoint(), 1);
    }
}
