use super::{Frame, Step, failed};
use crate::error::ParseError;
use crate::parser::full::{Context, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::token::{Goal, Mode, TokenKind};

fn delimiter(kind: TokenKind) -> bool {
    kind == TokenKind::Arrow || kind == TokenKind::Colon
}

pub(super) fn signature(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let item = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if !delimiter(item.kind) {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    let child = Request {
        pos: item.span.stop,
        depth: inner.depth,
        context: Context {
            allow_conditional_type: true,
            ..inner.context
        },
    };
    if let Err(e) = state.log.push(item) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::TypeOrPredicate),
        child,
        Frame::Cut(saved, child.pos),
    )
}

pub(super) fn annotation(src: Input<'_, '_>, mode: Mode, inner: Request) -> Step {
    let item = match scan(src, inner.pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != TokenKind::Colon {
        return failed(ParseError::Miss);
    }
    Step::Call(Rule::Node(NodeRule::SignatureReturn), inner, Frame::Forward)
}

#[cfg(test)]
mod tests {
    use super::super::{
        Frame, Step, enter_plain as enter, probe_incremental, resume_plain as resume,
    };
    use crate::full::{Context, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const SIGNATURE: Rule = Rule::Node(NodeRule::SignatureReturn);
    const ANNOTATION: Rule = Rule::Node(NodeRule::ReturnAnnotation);
    const NAME: Rule = Rule::Node(NodeRule::IdentifierReference);

    fn request(pos: usize, depth: usize) -> Request {
        Request {
            pos,
            depth,
            context: Context {
                allow_conditional_type: false,
                yield_context: true,
                await_context: true,
                type_probe: true,
                ..Context::root()
            },
        }
    }

    #[test]
    fn annotation_looks_for_a_colon_and_leaves_it_for_the_signature() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b"p /*a*/ : T";
        let Step::Call(Rule::Node(NodeRule::SignatureReturn), inner, Frame::Forward) =
            enter(src, &mut state, request(1, 4), ANNOTATION)
        else {
            panic!("expected the colon at the original position")
        };
        assert_eq!((inner.pos, inner.depth), (1, 3));
        assert!(!inner.context.allow_conditional_type);
        assert_eq!(state.log.checkpoint(), 0);
        assert!(matches!(
            probe_incremental(b"=> T", &mut state, request(0, 1), ANNOTATION),
            Err(StageError::Parse(ParseError::Miss))
        ));
    }

    #[test]
    fn signature_sets_only_conditional_type_permission_and_forwards_the_child() {
        for (src, stop) in [(" => T", 3), (" : T", 2)] {
            let src = src.as_bytes();
            let mut state = Parser::empty(Mode::Ts);
            let Step::Call(Rule::Node(NodeRule::TypeOrPredicate), child, frame) =
                enter(src, &mut state, request(0, 4), SIGNATURE)
            else {
                panic!("expected the return type")
            };
            assert_eq!((child.pos, child.depth), (stop, 3));
            assert!(child.context.allow_conditional_type && child.context.type_probe);
            assert!(child.context.yield_context && child.context.await_context);
            assert_eq!(state.log.checkpoint(), 1);
            let item = state.log.token(0).unwrap();
            assert_eq!((item.span.start, item.span.stop), (1, stop));
            let reply = probe_incremental(src, &mut state, child, NAME);
            let Step::Done(Ok(Value::Node(value))) = resume(src, &mut state, frame, reply) else {
                panic!("expected the returned node")
            };
            assert_eq!((value.span.start, value.span.stop), (stop + 1, src.len()));
            assert_eq!(state.log.checkpoint(), 2);
        }
    }

    #[test]
    fn delimiter_commits_a_miss_but_a_pending_child_restores_the_prefix() {
        for pending in [false, true] {
            let src = b"p =>  T";
            let mut state = Parser::empty(Mode::Ts);
            assert!(probe_incremental(src, &mut state, request(0, 1), NAME).is_ok());
            let Step::Call(_, _, frame) = enter(src, &mut state, request(1, 3), SIGNATURE) else {
                panic!("expected a committed delimiter")
            };
            assert_eq!(state.log.checkpoint(), 2);
            if pending {
                let error = StageError::Pending(Rule::Node(NodeRule::TypeQuery));
                assert!(matches!(
                    resume(src, &mut state, frame, Err(error)),
                    Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::TypeQuery))))
                ));
                assert_eq!(state.log.checkpoint(), 1);
                assert!(state.log.token(1).is_none());
            } else {
                let error = StageError::Parse(ParseError::Miss);
                assert!(matches!(
                    resume(src, &mut state, frame, Err(error)),
                    Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                        offset: 4
                    })))
                ));
                assert_eq!(state.log.checkpoint(), 2);
                assert!(matches!(state.log.token(1).unwrap().kind, TokenKind::Arrow));
            }
        }
    }

    #[test]
    fn lexical_errors_and_misses_precede_child_exhaustion() {
        for rule in [SIGNATURE, ANNOTATION] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(b" /*", &mut state, request(0, 1), rule),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset: 3 }
                )))
            ));
            assert!(matches!(
                probe_incremental(b" T", &mut state, request(0, 1), rule),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(state.log.checkpoint(), 0);
        }
        for (rule, depth, live) in [(ANNOTATION, 1, 0), (ANNOTATION, 2, 1), (SIGNATURE, 1, 1)] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(b": T", &mut state, request(0, depth), rule),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert_eq!(state.log.checkpoint(), live);
        }
    }
}
