use super::{Frame, Reply, Step, cursor, failed, pending};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Context, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

pub(super) struct Middle {
    saved: usize,
    inner: Request,
    test: Parsed,
    question: Parsed,
}

pub(super) struct Right {
    saved: usize,
    context: Context,
    test: Parsed,
    question: NodeId,
    yes: NodeId,
    colon: Parsed,
}

pub(super) fn start(state: &Parser, inner: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::LogicalOr),
        inner,
        Frame::ConditionalTest(state.log.checkpoint(), inner),
    )
}

pub(super) fn after_test(
    src: Input<'_, '_>,
    state: &mut Parser,
    saved: usize,
    inner: Request,
    reply: Reply,
) -> Step {
    let test = match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(test) => test,
            None => return Step::Done(Ok(x)),
        },
        other => return Step::Done(other),
    };
    let item = match scan(src, test.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != TokenKind::Question {
        return cursor::done(test);
    }
    let question = match record(state, inner.context, item, Kind::QuestionToken) {
        Ok(value) => value,
        Err(e) => return failed(e),
    };
    let child = Request {
        pos: question.span.stop,
        depth: inner.depth,
        context: Context {
            allow_in: true,
            allow_arrow_return: false,
            decorator: false,
            ..inner.context
        },
    };
    Step::Call(
        Rule::Node(NodeRule::AssignmentExpression),
        child,
        Frame::ConditionalTrue(Middle {
            saved,
            inner,
            test: test.node,
            question,
        }),
    )
}

pub(super) fn after_true(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: &Middle,
    reply: Reply,
) -> Step {
    let yes = match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(value) => value,
            None => return Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            return failed(ParseError::SyntaxError {
                offset: head.question.span.stop,
            });
        }
        Err(StageError::Pending(target)) => return pending(state, head.saved, target),
        other => return Step::Done(other),
    };
    let item = match scan(src, yes.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != TokenKind::Colon {
        return failed(ParseError::SyntaxError { offset: yes.stop });
    }
    let colon = match record(state, head.inner.context, item, Kind::ColonToken) {
        Ok(value) => value,
        Err(e) => return failed(e),
    };
    Step::Call(
        Rule::Node(NodeRule::AssignmentExpression),
        Request {
            pos: colon.span.stop,
            ..head.inner
        },
        Frame::ConditionalFalse(Right {
            saved: head.saved,
            context: head.inner.context,
            test: head.test,
            question: head.question.id,
            yes: yes.node.id,
            colon,
        }),
    )
}

pub(super) fn after_false(state: &mut Parser, head: &Right, reply: Reply) -> Step {
    match reply {
        Ok(x) => {
            let Some(item) = cursor::unpack(&x) else {
                return Step::Done(Ok(x));
            };
            let no = item.node;
            cursor::publish(
                state,
                Node {
                    span: Span {
                        start: head.test.span.start,
                        stop: no.span.stop,
                    },
                    context: head.context,
                    kind: Kind::ConditionalExpression(
                        head.test.id,
                        head.question,
                        head.yes,
                        head.colon.id,
                        no.id,
                    ),
                },
                item.stop,
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.colon.span.stop,
        }),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{
        Step, enter_plain as enter, probe_incremental, resume_plain as resume, suspend_declaration,
    };
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const CONDITIONAL: Rule = Rule::Node(NodeRule::ConditionalExpression);
    const NAME: Rule = Rule::Node(NodeRule::IdentifierReference);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                allow_in: false,
                decorator: true,
                yield_context: true,
                ..Context::root()
            },
        }
    }

    #[test]
    fn only_the_middle_arm_changes_context() {
        let src = b" x || y ? yield : yield, tail";
        let mut state = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(root)) = probe_incremental(src, &mut state, request(32), CONDITIONAL)
        else {
            panic!("expected a conditional")
        };
        assert_eq!((root.span.start, root.span.stop), (1, 23));
        let node = state.node(root.id).unwrap();
        let Kind::ConditionalExpression(test, question, yes, colon, no) = node.kind else {
            panic!("expected all five conditional children")
        };
        assert!(matches!(
            state.node(test).unwrap().kind,
            Kind::BinaryExpression(..)
        ));
        let question = state.node(question).unwrap();
        let colon = state.node(colon).unwrap();
        assert!(matches!(question.kind, Kind::QuestionToken));
        assert!(matches!(colon.kind, Kind::ColonToken));
        assert_eq!((question.span.start, question.span.stop), (8, 9));
        assert_eq!((colon.span.start, colon.span.stop), (16, 17));
        let yes = state.node(yes).unwrap();
        let no = state.node(no).unwrap();
        for arm in [yes, no] {
            assert!(matches!(arm.kind, Kind::YieldExpression(None, None)));
            assert!(arm.context.yield_context);
        }
        assert!(yes.context.allow_in && !yes.context.decorator);
        assert!(!yes.context.allow_arrow_return);
        for outer in [node, question, colon, no] {
            assert!(!outer.context.allow_in && outer.context.decorator);
            assert!(outer.context.allow_arrow_return);
        }
        assert_eq!(state.log.checkpoint(), 7);
        assert!(matches!(
            state.log.token(3).unwrap().kind,
            TokenKind::Question
        ));
        assert!(matches!(state.log.token(5).unwrap().kind, TokenKind::Colon));
    }

    #[test]
    fn only_the_middle_arm_consumes_in_when_the_outer_scope_forbids_it() {
        let src = b"x ? a in b : c in d";
        let mut state = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(32), CONDITIONAL)
        else {
            panic!("expected a conditional")
        };
        assert_eq!(p.span.stop, 14);
        let Kind::ConditionalExpression(_, _, yes, _, no) = state.node(p.id).unwrap().kind else {
            panic!("expected both branches")
        };
        let middle = state.node(yes).unwrap();
        let Kind::BinaryExpression(_, op, _) = middle.kind else {
            panic!("expected an in expression")
        };
        assert!(middle.context.allow_in && !middle.context.decorator);
        assert!(matches!(
            state.node(op).unwrap().kind,
            Kind::Operator(TokenKind::KwIn)
        ));
        let last = state.node(no).unwrap();
        assert!(matches!(last.kind, Kind::Identifier));
        assert!(!last.context.allow_in && last.context.decorator);
        assert_eq!(state.log.checkpoint(), 7);
    }

    #[test]
    fn condition_without_a_question_is_returned_unchanged() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"x + y = z";
        let Ok(Value::Node(item)) = probe_incremental(src, &mut state, request(32), CONDITIONAL)
        else {
            panic!("expected a binary expression")
        };
        assert_eq!((item.span.start, item.span.stop), (0, 5));
        assert!(matches!(
            state.node(item.id).unwrap().kind,
            Kind::BinaryExpression(..)
        ));
        assert_eq!(state.log.checkpoint(), 3);
    }

    #[test]
    fn missing_colon_blames_the_end_of_the_middle_arm() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"x?yield   ;", &mut state, request(32), CONDITIONAL),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 7 }))
        ));
        assert_eq!(state.log.checkpoint(), 3);
        assert!(matches!(
            probe_incremental(b"x?yield: /*", &mut state, request(32), CONDITIONAL),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 11 }
            )))
        ));
    }

    fn check_branch_miss(first: bool) {
        let src = b"x?y:z";
        let mut state = Parser::empty(Mode::Ts);
        let Step::Call(Rule::Node(NodeRule::LogicalOr), test, frame) =
            enter(src, &mut state, request(7), CONDITIONAL)
        else {
            panic!("expected a logical expression")
        };
        assert_eq!(test.depth, 6);
        let value = probe_incremental(src, &mut state, test, NAME);
        let Step::Call(Rule::Node(NodeRule::AssignmentExpression), yes, frame) =
            resume(src, &mut state, frame, value)
        else {
            panic!("expected the middle arm")
        };
        assert_eq!((yes.pos, yes.depth), (2, 6));
        let (frame, offset) = if first {
            (frame, 2)
        } else {
            let value = probe_incremental(src, &mut state, yes, NAME);
            let Step::Call(Rule::Node(NodeRule::AssignmentExpression), no, frame) =
                resume(src, &mut state, frame, value)
            else {
                panic!("expected the final arm")
            };
            assert_eq!((no.pos, no.depth), (4, 6));
            (frame, 4)
        };
        let miss = Err(StageError::Parse(ParseError::Miss));
        assert!(matches!(
            resume(src, &mut state, frame, miss),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError { offset: p })))
                if p == offset
        ));
    }

    #[test]
    fn children_share_depth_and_both_delimiters_cut_a_miss() {
        check_branch_miss(true);
        check_branch_miss(false);
        for (text, expected) in [("x? : y", 2), ("x?y: ;", 4)] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut state, request(32), CONDITIONAL),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == expected
            ));
        }
    }

    #[test]
    fn pending_in_either_arm_rewinds_to_before_the_test() {
        for src in ["p x?y=>{class C{}}:yield", "p x?yield:z=>{class C{}}"] {
            let src = src.as_bytes();
            let mut state = Parser::empty(Mode::Ts);
            assert!(probe_incremental(src, &mut state, request(1), NAME).is_ok());
            let mut q = request(32);
            q.pos = 1;
            assert!(matches!(
                suspend_declaration(src, &mut state, q, CONDITIONAL),
                Err(StageError::Pending(Rule::Node(
                    NodeRule::ExportedDeclaration
                )))
            ));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(matches!(
                state.log.token(0).unwrap().kind,
                TokenKind::Identifier
            ));
            assert!(state.log.token(1).is_none());
        }
    }
}
