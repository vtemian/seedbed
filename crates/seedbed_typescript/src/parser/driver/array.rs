use super::{Frame, Reply, Step, elision, failed, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

#[derive(Clone, Copy)]
pub(super) struct Spread {
    saved: usize,
    dots: Span,
    context: Context,
}

pub(super) fn spread(src: &[u8], state: &mut Parser, inner: Request) -> Step {
    let token = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if token.kind != TokenKind::Ellipsis {
        return failed(ParseError::Miss);
    }
    let head = Spread {
        saved: state.log.checkpoint(),
        dots: token.span,
        context: inner.context,
    };
    if let Err(e) = state.log.push(token) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::AssignmentExpression),
        Request {
            pos: head.dots.stop,
            ..inner
        },
        Frame::SpreadOperand(head),
    )
}

pub(super) fn after_spread(state: &mut Parser, head: Spread, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(child)) => publish(
            state,
            Node {
                span: Span {
                    start: head.dots.start,
                    stop: child.span.stop,
                },
                context: head.context,
                kind: Kind::SpreadElement(child.id),
            },
        ),
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.dots.stop,
        }),
        Err(StageError::Pending(target)) => {
            state.log.rewind(head.saved);
            Step::Done(Err(StageError::Pending(target)))
        }
        other => Step::Done(other),
    }
}

fn choice(inner: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::SpreadElement),
        inner,
        Frame::AfterSpread(inner),
    )
}

pub(super) fn argument(inner: Request) -> Step {
    choice(Request {
        context: Context {
            allow_in: true,
            decorator: false,
            ..inner.context
        },
        ..inner
    })
}

pub(super) fn element(src: &[u8], state: &mut Parser, inner: Request) -> Step {
    let item = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != TokenKind::Comma {
        return choice(inner);
    }
    elision(state, inner, item)
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter, probe_incremental, resume};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const SPREAD: Rule = Rule::Node(NodeRule::SpreadElement);
    const ARGUMENT: Rule = Rule::Node(NodeRule::Argument);
    const ELEMENT: Rule = Rule::Node(NodeRule::ArrayElement);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                yield_context: true,
                allow_in: false,
                decorator: true,
                ..Context::root()
            },
        }
    }

    #[test]
    fn only_arguments_restore_in_and_leave_the_decorator_scope() {
        for (rule, depth, allow_in) in
            [(SPREAD, 3, false), (ELEMENT, 4, false), (ARGUMENT, 4, true)]
        {
            let src = b" ... yield,";
            let mut short = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src, &mut short, request(depth - 1), rule),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let mut state = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(depth), rule)
            else {
                panic!("expected a spread")
            };
            let node = state.node(p.id).unwrap();
            let Kind::SpreadElement(id) = node.kind else {
                panic!("expected the assignment child")
            };
            assert_eq!((node.span.start, node.span.stop), (1, 10));
            let child = state.node(id).unwrap();
            assert!(matches!(child.kind, Kind::YieldExpression(None, None)));
            assert_eq!((child.span.start, child.span.stop), (5, 10));
            for item in [node, child] {
                assert_eq!(item.context.allow_in, allow_in);
                assert_ne!(item.context.decorator, allow_in);
                assert!(item.context.yield_context);
            }
            assert_eq!(state.log.checkpoint(), 2);
            assert!(matches!(
                state.log.token(0).unwrap().kind,
                TokenKind::Ellipsis
            ));
        }
        for (rule, allow_in) in [(ELEMENT, false), (ARGUMENT, true)] {
            let mut state = Parser::empty(Mode::Ts);
            let Ok(Value::Node(p)) = probe_incremental(b"yield,", &mut state, request(3), rule)
            else {
                panic!("expected a bare assignment")
            };
            let node = state.node(p.id).unwrap();
            assert!(matches!(node.kind, Kind::YieldExpression(None, None)));
            assert_eq!(node.context.allow_in, allow_in);
            assert_ne!(node.context.decorator, allow_in);
            assert_eq!(state.log.checkpoint(), 1);
        }
    }

    #[test]
    fn elision_keeps_the_pre_trivia_position_and_commits_the_comma() {
        let src = b" /*x*/ ,y";
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(src, &mut state, request(1), SPREAD),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert!(matches!(
            probe_incremental(src, &mut state, request(3), ARGUMENT),
            Err(StageError::Pending(Rule::Node(NodeRule::ArrowFunction)))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        let Ok(Value::At(p, stop)) = probe_incremental(src, &mut state, request(1), ELEMENT) else {
            panic!("expected an omitted expression")
        };
        assert_eq!((p.span.start, p.span.stop, stop), (0, 0, 8));
        assert!(matches!(
            state.node(p.id).unwrap().kind,
            Kind::OmittedExpression
        ));
        assert!(matches!(state.log.token(0).unwrap().kind, TokenKind::Comma));
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn spread_cuts_only_a_missing_assignment() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b" ... ;";
        let Step::Call(Rule::Node(NodeRule::AssignmentExpression), inner, frame) =
            enter(src, &mut state, request(3), SPREAD)
        else {
            panic!("expected an assignment")
        };
        assert_eq!((inner.depth, inner.pos), (2, 4));
        let miss = Err(StageError::Parse(ParseError::Miss));
        assert!(matches!(
            resume(src, &mut state, frame, miss),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 4
            })))
        ));
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b" ... /*", &mut state, request(3), SPREAD),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 7 }
            )))
        ));
    }
}
