use super::probe_incremental;
use crate::full::{Context, Parser, Request, StageError};
use crate::{Mode, NodeRule, ParseError, Rule};

fn request(depth: usize) -> Request {
    Request {
        pos: 0,
        depth,
        context: Context::root(),
    }
}

#[test]
fn failed_quoted_candidates_leave_the_source_and_log_untouched() {
    for src in ["'x'", "'constructor' : T;", "'constructor'<T>(){}", "x(){}"] {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(
                src.as_bytes(),
                &mut s,
                request(64),
                Rule::Node(NodeRule::ConstructorDeclaration),
            ),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
    let mut s = Parser::empty(Mode::Tsx);
    assert!(matches!(
        probe_incremental(
            b"'x' /*",
            &mut s,
            request(64),
            Rule::Node(NodeRule::ConstructorDeclaration),
        ),
        Err(StageError::Parse(ParseError::Lexical(_)))
    ));
}
