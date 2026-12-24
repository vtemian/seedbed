use super::probe_incremental;
use crate::full::{Context, Parser, Request, StageError, Value};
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
