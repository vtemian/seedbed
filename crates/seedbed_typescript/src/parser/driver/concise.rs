use super::{Frame, Step, failed};
use crate::error::ParseError;
use crate::parser::full::{Context, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::token::{Goal, Mode, TokenKind};

pub(super) fn start(src: Input<'_, '_>, mode: Mode, inner: Request) -> Step {
    let first = match scan(src, inner.pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if first.kind != TokenKind::LeftBrace {
        return Step::Call(
            Rule::Node(NodeRule::AssignmentExpression),
            inner,
            Frame::Forward,
        );
    }
    let context = Context {
        yield_context: false,
        allow_arrow_return: true,
        declaration_export: None,
        async_modifier: false,
        decorator: false,
        ..inner.context
    };
    Step::Call(
        Rule::Node(NodeRule::Block),
        Request { context, ..inner },
        Frame::Forward,
    )
}

#[cfg(test)]
mod tests {
    use super::super::{Frame, Step, enter_plain as enter, probe_incremental};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const BODY: Rule = Rule::Node(NodeRule::ConciseBody);

    fn request(depth: usize, active: bool) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                await_context: active,
                yield_context: true,
                decorator: true,
                allow_in: false,
                allow_arrow_return: false,
                ..Context::root()
            },
        }
    }

    #[test]
    fn opening_brace_is_left_for_the_scoped_block() {
        for active in [false, true] {
            let mut state = Parser::empty(Mode::Tsx);
            let mut q = request(5, active);
            q.pos = 1;
            let Step::Call(Rule::Node(NodeRule::Block), child, Frame::Forward) =
                enter(b"x /*a*/ {}", &mut state, q, BODY)
            else {
                panic!("expected a block")
            };
            assert_eq!((child.pos, child.depth), (1, 4));
            assert_eq!(child.context.await_context, active);
            assert!(!child.context.yield_context && !child.context.decorator);
            assert!(child.context.allow_arrow_return);
            assert!(!child.context.allow_in);
            assert_eq!(state.log.checkpoint(), 0);
        }
    }

    #[test]
    fn expression_preserves_the_request_and_records_only_its_own_tokens() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b" /*a*/ yield";
        let Ok(Value::Node(body)) = probe_incremental(src, &mut state, request(3, true), BODY)
        else {
            panic!("expected a yield expression")
        };
        let node = state.node(body.id).unwrap();
        assert!(matches!(node.kind, Kind::YieldExpression(None, None)));
        assert!(node.context.yield_context && node.context.await_context);
        assert!(node.context.decorator && !node.context.allow_in);
        assert!(!node.context.allow_arrow_return);
        assert_eq!((body.span.start, body.span.stop), (7, src.len()));
        assert_eq!(state.log.checkpoint(), 1);
        assert!(matches!(
            state.log.token(0).unwrap().kind,
            TokenKind::KwYield
        ));
    }

    #[test]
    fn lookahead_precedes_child_depth_and_reports_lexical_errors() {
        let mut state = Parser::empty(Mode::Ts);
        for src in [b"{", b"x"] {
            assert!(matches!(
                probe_incremental(src, &mut state, request(1, false), BODY),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
        }
        assert!(matches!(
            probe_incremental(b"/*", &mut state, request(1, false), BODY),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 2 }
            )))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }
}
