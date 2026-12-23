use super::{declaration_ahead, probe_incremental};
use crate::full::{Context, Parser, Request, StageError};
use crate::{Mode, NodeRule, ParseError, Rule};

fn request(pos: usize) -> Request {
    Request {
        pos,
        depth: 64,
        context: Context::root(),
    }
}

#[test]
fn declaration_probe_is_contextual_and_restores_its_cursor() {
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
            declaration_ahead::ahead(src, Mode::Tsx, request(0)),
            "{text}"
        );
        let mut s = Parser::empty(Mode::Tsx);
        let target = Rule::Node(NodeRule::Declaration);
        assert!(matches!(
            probe_incremental(src, &mut s, request(0), target),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(s.log.checkpoint(), 0);
        let mut shallow = request(0);
        shallow.depth = 1;
        assert!(matches!(
            probe_incremental(src, &mut s, shallow, target),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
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
            !declaration_ahead::ahead(text.as_bytes(), Mode::Ts, request(0)),
            "{text}"
        );
    }
}
