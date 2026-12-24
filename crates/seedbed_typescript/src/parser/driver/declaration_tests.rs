use super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
use crate::full::{Context, Kind, Parser, Request, StageError, Value};
use crate::{Mode, NodeRule, ParseError, Rule};

const EXPORTED: Rule = Rule::Node(NodeRule::ExportedDeclaration);
const DECLARATION: Rule = Rule::Node(NodeRule::Declaration);

fn request(pos: usize) -> Request {
    Request {
        pos,
        depth: 64,
        context: Context::root(),
    }
}

#[test]
fn the_group_owns_the_outer_span_and_the_worker_keeps_the_keyword_start() {
    for mode in [Mode::Ts, Mode::Tsx] {
        for (src, start, keyword, modifiers, exported, ambient, asynchronous) in [
            (
                " /*π*/ export default class {}",
                "export",
                "class",
                2,
                Some(true),
                false,
                false,
            ),
            (
                "@d export class C{}",
                "@",
                "class",
                2,
                Some(false),
                false,
                false,
            ),
            (
                "export default @d class {}",
                "export",
                "class",
                3,
                Some(true),
                false,
                false,
            ),
            (
                "export async function* f(){}",
                "export",
                "function",
                2,
                Some(false),
                false,
                true,
            ),
            (
                "export declare function f():T;",
                "export",
                "function",
                2,
                Some(false),
                true,
                false,
            ),
            (
                "declare class C{}",
                "declare",
                "class",
                1,
                None,
                true,
                false,
            ),
            (
                "async function f(){}",
                "async",
                "function",
                1,
                None,
                false,
                true,
            ),
        ] {
            let mut state = Parser::empty(mode);
            let Ok(Value::Node(n)) =
                probe_incremental(src.as_bytes(), &mut state, request(0), DECLARATION)
            else {
                panic!("expected declaration in {src}")
            };
            assert_eq!(n.span.start, src.find(start).unwrap());
            assert_eq!(n.span.stop, src.len());
            let Kind::ModifiedDeclaration(ms, child, amb) = &state.node(n.id).unwrap().kind else {
                panic!("expected modifier list in {src}")
            };
            assert_eq!(*amb, ambient);
            assert_eq!(ms.values.len(), modifiers);
            assert_eq!(ms.span.start, 0);
            let body = state.node(*child).unwrap();
            assert_eq!(body.span.start, src.find(keyword).unwrap());
            assert_eq!(body.span.stop, src.len());
            assert_eq!(body.context.async_modifier, asynchronous);
            assert_eq!(body.context.declaration_export, exported);
            assert_eq!(body.context.ambient, ambient);
        }
    }
}

#[test]
fn group_mismatch_rewinds_to_a_nonempty_prefix() {
    for src in [
        "p @d class C{}",
        "p declare namespace N{}",
        "p export {x};",
        "p export default x;",
    ] {
        let mut state = Parser::empty(Mode::Ts);
        let id = Rule::Node(NodeRule::IdentifierReference);
        let bytes = src.as_bytes();
        assert!(probe_incremental(bytes, &mut state, request(0), id).is_ok());
        assert!(matches!(
            probe_incremental(bytes, &mut state, request(1), EXPORTED),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert!(state.log.token(1).is_none());
        let Ok(Value::Node(n)) = probe_incremental(bytes, &mut state, request(1), DECLARATION)
        else {
            panic!("expected declaration in {src}")
        };
        assert_eq!(n.span.stop, src.len());
    }
}

#[test]
fn the_group_commits_after_the_last_modifier_and_retries_only_on_miss() {
    let mut state = Parser::empty(Mode::Ts);
    assert!(matches!(
        probe_incremental(b"export nonsense", &mut state, request(0), EXPORTED),
        Err(StageError::Parse(ParseError::SyntaxError { offset: 6 }))
    ));
    for rule in [EXPORTED, DECLARATION] {
        let q = Request {
            depth: 1,
            ..request(0)
        };
        let mut state = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(b"export const x = 1;", &mut state, q, rule),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }
    for src in [
        "import('x')",
        "import.meta",
        "async\nfunction f(){}",
        "type\nT=number",
    ] {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(src.as_bytes(), &mut state, request(0), DECLARATION),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }
}

#[test]
fn a_suspended_worker_discards_group_tokens() {
    let src = b"p export default async function f(){}";
    let mut state = Parser::empty(Mode::Ts);
    let id = Rule::Node(NodeRule::IdentifierReference);
    assert!(probe_incremental(src, &mut state, request(0), id).is_ok());
    let mut step = enter(src, &mut state, request(1), EXPORTED);
    while let Step::Call(target, child, frame) = step {
        let reply = if matches!(target, Rule::Node(NodeRule::FunctionDeclaration)) {
            assert_eq!(state.log.checkpoint(), 4);
            Err(StageError::Pending(target))
        } else {
            probe_incremental(src, &mut state, child, target)
        };
        step = resume(src, &mut state, frame, reply);
    }
    assert!(matches!(
        step,
        Step::Done(Err(StageError::Pending(Rule::Node(
            NodeRule::FunctionDeclaration
        ))))
    ));
    assert_eq!(state.log.checkpoint(), 1);
    assert!(state.log.token(1).is_none());
}
