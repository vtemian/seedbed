use super::{Frame, Next, Reply, Step, TypeFrame, annotation, cursor, failed, pending};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, Parser, Request, TypeOperator};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Head {
    context: Context,
    saved: usize,
    span: Span,
    operator: TypeOperator,
}

fn select(kind: TokenKind) -> Option<TypeOperator> {
    if kind == TokenKind::KwKeyof {
        Some(TypeOperator::Keyof)
    } else if kind == TokenKind::KwUnique {
        Some(TypeOperator::Unique)
    } else if kind == TokenKind::KwReadonly {
        Some(TypeOperator::Readonly)
    } else {
        None
    }
}

pub(super) fn boundary(kind: TokenKind, intersection: bool) -> bool {
    annotation::boundary(kind)
        || kind == TokenKind::Bar
        || (intersection && kind == TokenKind::Ampersand)
}

pub(super) fn postfix(q: Request) -> Step {
    let context = Context {
        yield_context: false,
        await_context: false,
        allow_conditional_type: true,
        ..q.context
    };
    Step::Call(
        Rule::Node(NodeRule::PostfixType),
        Request { context, ..q },
        Frame::Forward,
    )
}

fn finish(state: &mut Parser, head: Head, operand: cursor::Read) -> Step {
    cursor::publish(
        state,
        Node {
            span: Span {
                start: head.span.start,
                stop: operand.node.span.stop,
            },
            context: head.context,
            kind: Kind::TypeOperator(head.operator, operand.node.id),
        },
        operand.stop,
    )
}

pub(super) fn after_operand(state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => finish(state, head, item),
            None => Step::Done(Ok(value)),
        },
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.span.stop,
        }),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other @ Err(_) => Step::Done(other),
    }
}

fn operand(src: Input<'_, '_>, state: &mut Parser, head: Head, child: Request) -> Step {
    if child.context.type_probe {
        let next = match scan(src, child.pos, Goal::TypeDelimiter, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if boundary(next.kind, true) {
            return match annotation::missing(state, child) {
                Step::Done(Ok(Value::Node(node))) => finish(
                    state,
                    head,
                    cursor::Read {
                        node,
                        stop: node.span.stop,
                    },
                ),
                other @ (Step::Call(..) | Step::Doc(..) | Step::Done(_)) => other,
            };
        }
    }
    Step::Call(
        Rule::Node(NodeRule::TypeOperator),
        child,
        Frame::Types(Box::new(TypeFrame::Operand(head))),
    )
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let item = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let Some(operator) = select(item.kind) else {
        return Step::Call(
            Rule::Node(NodeRule::InferType),
            inner,
            Frame::Retry(inner, Next::TypePostfix),
        );
    };
    if invalid_escape(inner.context, item.flags) {
        return failed(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    let head = Head {
        context: inner.context,
        saved: state.log.checkpoint(),
        span: item.span,
        operator,
    };
    let child = Request {
        pos: item.span.stop,
        ..inner
    };
    if let Err(e) = state.log.push(item) {
        return failed(e);
    }
    operand(src, state, head, child)
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
    use crate::full::{Context, Kind, Parser, Request, StageError, TypeOperator, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    const OPERATOR: Rule = Rule::Node(NodeRule::TypeOperator);

    fn request(depth: usize, probe: bool) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                type_probe: probe,
                yield_context: true,
                await_context: true,
                allow_conditional_type: false,
                ..Context::root()
            },
        }
    }

    #[test]
    fn prefixes_nest_right_and_only_postfix_enters_a_conditional_arm() {
        let text = " keyof /*π*/ readonly number[]";
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut s = Parser::empty(mode);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(5, false), OPERATOR),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) =
                probe_incremental(text.as_bytes(), &mut s, request(6, false), OPERATOR)
            else {
                panic!("expected both operators")
            };
            assert_eq!((n.span.start, n.span.stop), (1, text.len()));
            let Kind::TypeOperator(TypeOperator::Keyof, right) = s.node(n.id).unwrap().kind else {
                panic!("expected keyof")
            };
            let inner = s.node(right).unwrap();
            assert_eq!(inner.span.start, text.find("readonly").unwrap());
            assert!(inner.context.await_context && inner.context.yield_context);
            assert!(!inner.context.allow_conditional_type);
            let Kind::TypeOperator(TypeOperator::Readonly, ty) = inner.kind else {
                panic!("expected readonly")
            };
            let array = s.node(ty).unwrap();
            assert!(matches!(array.kind, Kind::ArrayType(_)));
            assert!(!array.context.await_context && !array.context.yield_context);
            assert!(array.context.allow_conditional_type);
            assert_eq!(s.log.checkpoint(), 5);
        }
    }

    #[test]
    fn infer_is_selected_before_postfix_and_retains_the_outer_context() {
        let mut s = Parser::empty(Mode::Ts);
        let Ok(Value::Node(n)) = probe_incremental(b"infer T", &mut s, request(4, false), OPERATOR)
        else {
            panic!("expected infer")
        };
        let node = s.node(n.id).unwrap();
        assert!(matches!(node.kind, Kind::InferType(_)));
        assert!(node.context.await_context && node.context.yield_context);
        assert!(!node.context.allow_conditional_type);
        assert_eq!((n.span.stop, s.log.checkpoint()), (7, 2));
    }

    #[test]
    fn missing_constituents_use_the_type_delimiter_goal_before_spending_child_depth() {
        for text in [
            "unique /*π*/ >>=",
            "unique,",
            "unique|",
            "unique&",
            "unique=>",
        ] {
            let mut s = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(n)) =
                probe_incremental(text.as_bytes(), &mut s, request(1, true), OPERATOR)
            else {
                panic!("expected a missing type")
            };
            let Kind::TypeOperator(TypeOperator::Unique, child) = s.node(n.id).unwrap().kind else {
                panic!("expected unique")
            };
            let missing = s.node(child).unwrap();
            assert!(matches!(missing.kind, Kind::MissingTypeReference));
            assert_eq!((missing.span.start, missing.span.stop), (6, 6));
            assert_eq!((n.span.stop, s.log.checkpoint()), (6, 1));
        }
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"unique&", &mut s, request(1, false), OPERATOR),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            probe_incremental(b"unique /*", &mut s, request(1, true), OPERATOR),
            Err(StageError::Parse(ParseError::Lexical(_)))
        ));
    }

    #[test]
    fn probe_operator_ends_at_the_operand_span_and_keeps_the_qualified_cursor() {
        let mut s = Parser::empty(Mode::Ts);
        let Ok(Value::At(n, stop)) =
            probe_incremental(b"keyof .x", &mut s, request(64, true), OPERATOR)
        else {
            panic!("expected a recovered operand")
        };
        assert_eq!((n.span.stop, stop), (5, 8));
        assert!(matches!(s.node(n.id).unwrap().kind, Kind::TypeOperator(..)));
    }

    #[test]
    fn escaped_operators_are_accepted_only_in_a_probe() {
        let mut s = Parser::empty(Mode::Ts);
        for src in [r" k\u0065yof,", r" \u{75}nique,", r" r\u0065adonly,"] {
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(1, false), OPERATOR),
                Err(StageError::Parse(ParseError::SyntaxError { offset: 1 }))
            ));
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(1, true), OPERATOR),
                Ok(Value::Node(n)) if n.span.stop == src.len() - 1
            ));
        }
    }

    #[test]
    fn pending_restores_the_prefix_and_a_miss_is_cut_after_the_keyword() {
        let src = b"p keyof /*t*/ T";
        let mut s = Parser::empty(Mode::Tsx);
        let name = Rule::Node(NodeRule::IdentifierReference);
        assert!(probe_incremental(src, &mut s, request(1, false), name).is_ok());
        let mut q = request(2, false);
        q.pos = 1;
        let Step::Call(Rule::Node(NodeRule::TypeOperator), child, frame) =
            enter(src, &mut s, q, OPERATOR)
        else {
            panic!("expected recursive operator")
        };
        assert_eq!((child.pos, child.depth, s.log.checkpoint()), (7, 1, 2));
        let pending = Err(StageError::Pending(Rule::Node(NodeRule::TypeQuery)));
        assert!(matches!(
            resume(src, &mut s, frame, pending),
            Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::TypeQuery))))
        ));
        assert_eq!(s.log.checkpoint(), 1);
        let Step::Call(_, _, frame) = enter(src, &mut s, q, OPERATOR) else {
            panic!("expected another operand")
        };
        let miss = Err(StageError::Parse(ParseError::Miss));
        assert!(matches!(
            resume(src, &mut s, frame, miss),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 7
            })))
        ));
    }
}
