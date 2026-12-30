use super::{Frame, Next, Reply, Step, TypeFrame, annotation, cursor, failed, pending};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, NodeId, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Head {
    saved: usize,
    q: Request,
    check: cursor::Read,
}

#[derive(Clone, Copy)]
pub(super) enum Phase {
    Bound,
    Yes(NodeId),
    No(NodeId, NodeId),
}

pub(super) fn entry(src: Input<'_, '_>, inner: Request) -> Step {
    if src.javascript.is_some() {
        return failed(ParseError::Miss);
    }
    let child = Request {
        context: Context {
            yield_context: false,
            await_context: false,
            ..inner.context
        },
        ..inner
    };
    Step::Call(
        Rule::Node(NodeRule::FunctionType),
        child,
        Frame::Retry(child, Next::ConstructorType),
    )
}

pub(super) fn start(state: &Parser, inner: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::UnionType),
        inner,
        Frame::Types(Box::new(TypeFrame::Check(state.log.checkpoint(), inner))),
    )
}

fn child(head: Head, phase: Phase, pos: usize) -> Request {
    Request {
        pos,
        depth: head.q.depth,
        context: Context {
            yield_context: false,
            await_context: false,
            allow_conditional_type: !matches!(phase, Phase::Bound),
            ..head.q.context
        },
    }
}

fn operand(src: Input<'_, '_>, state: &mut Parser, head: Head, phase: Phase, pos: usize) -> Step {
    if head.q.context.type_probe {
        let t = match scan(src, pos, Goal::TypeDelimiter, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if annotation::boundary(t.kind) {
            return annotation::missing(state, Request { pos, ..head.q });
        }
    }
    Step::Call(
        Rule::Node(NodeRule::Type),
        child(head, phase, pos),
        Frame::Types(Box::new(TypeFrame::Conditional(head, phase))),
    )
}

fn separator(phase: Phase) -> TokenKind {
    match phase {
        Phase::Yes(_) => TokenKind::Question,
        Phase::Bound | Phase::No(..) => TokenKind::Colon,
    }
}

fn arm(src: Input<'_, '_>, state: &mut Parser, head: Head, phase: Phase, pos: usize) -> Step {
    let t = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if t.kind != separator(phase) {
        if head.q.context.type_probe {
            return operand(src, state, head, phase, pos);
        }
        return failed(ParseError::SyntaxError {
            offset: t.span.start,
        });
    }
    let next = t.span.stop;
    if let Err(e) = state.log.push(t) {
        return failed(e);
    }
    operand(src, state, head, phase, next)
}

fn emit(state: &mut Parser, head: Head, bound: NodeId, yes: NodeId, no: cursor::Read) -> Step {
    cursor::publish(
        state,
        Node {
            span: Span {
                start: head.check.node.span.start,
                stop: no.node.span.stop,
            },
            context: head.q.context,
            kind: Kind::ConditionalType(head.check.node.id, bound, yes, no.node.id),
        },
        no.stop,
    )
}

fn after_yes(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    bound: NodeId,
    yes: cursor::Read,
) -> Step {
    let phase = Phase::No(bound, yes.node.id);
    match arm(src, state, head, phase, yes.stop) {
        Step::Done(Ok(Value::Node(node))) => emit(
            state,
            head,
            bound,
            yes.node.id,
            cursor::Read {
                node,
                stop: node.span.stop,
            },
        ),
        other @ (Step::Call(..) | Step::Doc(..) | Step::Done(_)) => other,
    }
}

fn after_bound(src: Input<'_, '_>, state: &mut Parser, head: Head, bound: cursor::Read) -> Step {
    let phase = Phase::Yes(bound.node.id);
    match arm(src, state, head, phase, bound.stop) {
        Step::Done(Ok(Value::Node(node))) => after_yes(
            src,
            state,
            head,
            bound.node.id,
            cursor::Read {
                node,
                stop: node.span.stop,
            },
        ),
        other @ (Step::Call(..) | Step::Doc(..) | Step::Done(_)) => other,
    }
}

fn body(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    match operand(src, state, head, Phase::Bound, head.q.pos) {
        Step::Done(Ok(Value::Node(node))) => after_bound(
            src,
            state,
            head,
            cursor::Read {
                node,
                stop: node.span.stop,
            },
        ),
        other @ (Step::Call(..) | Step::Doc(..) | Step::Done(_)) => other,
    }
}

pub(super) fn after_check(
    src: Input<'_, '_>,
    state: &mut Parser,
    saved: usize,
    q: Request,
    reply: Reply,
) -> Step {
    let check = match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => item,
            None => return Step::Done(Ok(value)),
        },
        other @ Err(_) => return Step::Done(other),
    };
    if !q.context.allow_conditional_type {
        return cursor::done(check);
    }
    let kw = match scan(src, check.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if kw.preceding_line_break() || kw.kind != TokenKind::KwExtends {
        return cursor::done(check);
    }
    if invalid_escape(q.context, kw.flags) {
        return failed(ParseError::SyntaxError {
            offset: kw.span.start,
        });
    }
    let pos = kw.span.stop;
    if let Err(e) = state.log.push(kw) {
        return failed(e);
    }
    let head = Head {
        saved,
        q: Request { pos, ..q },
        check,
    };
    body(src, state, head)
}

fn advance(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    phase: Phase,
    item: cursor::Read,
) -> Step {
    match phase {
        Phase::Bound => after_bound(src, state, head, item),
        Phase::Yes(bound) => after_yes(src, state, head, bound, item),
        Phase::No(bound, yes) => emit(state, head, bound, yes, item),
    }
}

pub(super) fn resume(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    phase: Phase,
    reply: Reply,
) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => advance(src, state, head, phase, item),
            None => Step::Done(Ok(value)),
        },
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        Err(StageError::Parse(ParseError::Miss)) => {
            failed(ParseError::SyntaxError { offset: head.q.pos })
        }
        other @ Err(_) => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
    use crate::full::{Context, Kind, Parsed, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule, TokenKind};

    const TYPE: Rule = Rule::Node(NodeRule::Type);
    const CONDITIONAL: Rule = Rule::Node(NodeRule::ConditionalType);
    const WORD: Rule = Rule::Node(NodeRule::KeywordType);

    fn request() -> Request {
        Request {
            pos: 0,
            depth: 64,
            context: Context {
                await_context: true,
                yield_context: true,
                ..Context::root()
            },
        }
    }

    fn parsed(s: &mut Parser, text: &str, q: Request) -> Parsed {
        let Ok(Value::Node(n)) = probe_incremental(text.as_bytes(), s, q, TYPE) else {
            panic!("expected a type in {text}")
        };
        n
    }

    fn nested(mode: Mode) {
        let mut s = Parser::empty(mode);
        let text =
            " number extends infer U extends string ? boolean extends void ? 1 : 2 : number[]";
        let n = parsed(&mut s, text, request());
        assert_eq!((n.span.start, n.span.stop), (1, text.len()));
        let root = s.node(n.id).unwrap();
        let Kind::ConditionalType(check, bound, yes, no) = root.kind else {
            panic!("expected a conditional type")
        };
        assert!(!root.context.await_context && !root.context.yield_context);
        assert!(matches!(
            s.node(check).unwrap().kind,
            Kind::KeywordType(TokenKind::KwNumber)
        ));
        let extended = s.node(bound).unwrap();
        assert!(!extended.context.allow_conditional_type);
        let Kind::InferType(param) = extended.kind else {
            panic!("expected a constrained infer type")
        };
        assert!(matches!(
            s.node(param).unwrap().kind,
            Kind::TypeParameter {
                constraint: Some(_),
                ..
            }
        ));
        let arm = s.node(yes).unwrap();
        assert!(arm.context.allow_conditional_type);
        assert!(matches!(arm.kind, Kind::ConditionalType(..)));
        assert!(matches!(s.node(no).unwrap().kind, Kind::ArrayType(_)));
        assert_eq!(s.log.checkpoint(), 18);
    }

    #[test]
    fn nested_conditionals_clear_function_flags_and_infer_owns_the_inner_constraint() {
        nested(Mode::Ts);
        nested(Mode::Tsx);
    }

    #[test]
    fn conditional_type_preserves_recovery_in_each_arm() {
        let mut q = request();
        q.context.type_probe = true;
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut s = Parser::empty(mode);
            assert!(matches!(
                probe_incremental(b" .x", &mut s, q, TYPE),
                Ok(Value::At(n, 3)) if n.span.stop == 0
            ));
            let src = b"number extends string ? .x : .y";
            let Ok(Value::At(n, end)) = probe_incremental(src, &mut s, q, TYPE) else {
                panic!("expected a recovered conditional type")
            };
            assert_eq!(end, src.len());
            assert_eq!(n.span.stop, src.len() - 3);
            let Kind::ConditionalType(_, _, yes, no) = s.node(n.id).unwrap().kind else {
                panic!("expected both arms")
            };
            assert_eq!(s.node(yes).unwrap().span.stop, 23);
            assert_eq!(s.node(no).unwrap().span.stop, n.span.stop);
        }
    }

    #[test]
    fn number_requires_eight_levels_including_the_type_rule() {
        let mut s = Parser::empty(Mode::Ts);
        let mut q = request();
        q.depth = 7;
        assert!(matches!(
            probe_incremental(b"number", &mut s, q, TYPE),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert_eq!(s.log.checkpoint(), 0);
        q.depth = 8;
        let n = parsed(&mut s, "number", q);
        assert!(matches!(
            s.node(n.id).unwrap().kind,
            Kind::KeywordType(TokenKind::KwNumber)
        ));
    }

    #[test]
    fn function_constructor_and_conditional_share_the_type_scope() {
        for text in ["() => number", "new () => number", "infer await", "42"] {
            let mut s = Parser::empty(Mode::Ts);
            let n = parsed(&mut s, text, request());
            assert_eq!(n.span.stop, text.len());
            let item = s.node(n.id).unwrap();
            assert!(!item.context.await_context && !item.context.yield_context);
            match text {
                "() => number" => assert!(matches!(item.kind, Kind::FunctionType { .. })),
                "new () => number" => assert!(matches!(item.kind, Kind::ConstructorType { .. })),
                "infer await" => assert!(matches!(item.kind, Kind::InferType(_))),
                _ => assert!(matches!(item.kind, Kind::LiteralType(_))),
            }
        }
        let mut s = Parser::empty(Mode::Ts);
        let q = Request {
            depth: 1,
            ..request()
        };
        assert!(matches!(
            probe_incremental(b"/*", &mut s, q, TYPE),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }

    #[test]
    fn line_break_or_disabled_conditionals_leave_the_keyword_unconsumed() {
        for (text, enabled) in [
            ("number extends string ? 1 : 2", false),
            ("number\nextends string ? 1 : 2", true),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            let mut q = request();
            q.context.allow_conditional_type = enabled;
            let n = parsed(&mut s, text, q);
            assert_eq!(n.span.stop, 6);
            assert_eq!(s.log.checkpoint(), 1);
        }
    }

    #[test]
    fn strict_separators_point_past_trivia_while_probes_recover_three_missing_types() {
        for text in ["number extends string  ,", "number extends string ? 1   ,"] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(), TYPE),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == text.len() - 1
            ));
        }
        let mut s = Parser::empty(Mode::Tsx);
        let mut q = request();
        q.context.type_probe = true;
        let n = parsed(&mut s, "number extends ,", q);
        let Kind::ConditionalType(_, bound, yes, no) = s.node(n.id).unwrap().kind else {
            panic!("expected a recovered conditional type")
        };
        assert_eq!((n.span.stop, s.log.checkpoint()), (14, 2));
        for id in [bound, yes, no] {
            let child = s.node(id).unwrap();
            assert!(matches!(child.kind, Kind::MissingTypeReference));
            assert!(child.context.allow_conditional_type);
            assert_eq!((child.span.start, child.span.stop), (14, 14));
        }
    }

    fn interrupt(at: usize, pending: bool) {
        let src = b"p number extends string ? boolean : object";
        let mut s = Parser::empty(Mode::Ts);
        let q = request();
        let prefix = Rule::Node(NodeRule::IdentifierReference);
        assert!(probe_incremental(src, &mut s, q, prefix).is_ok());
        let Step::Call(Rule::Node(NodeRule::UnionType), first, f) =
            enter(src, &mut s, Request { pos: 1, ..q }, CONDITIONAL)
        else {
            panic!("expected a union")
        };
        let value = probe_incremental(src, &mut s, first, WORD);
        let mut step = resume(src, &mut s, f, value);
        for i in 0..=at {
            let Step::Call(Rule::Node(NodeRule::Type), child, frame) = step else {
                panic!("expected operand {i}")
            };
            assert_eq!(child.depth, q.depth - 1);
            assert_eq!(child.context.allow_conditional_type, i != 0);
            assert!(!child.context.yield_context && !child.context.await_context);
            let reply = if i < at {
                probe_incremental(src, &mut s, child, WORD)
            } else if pending {
                Err(StageError::Pending(Rule::Node(NodeRule::TypeQuery)))
            } else {
                Err(StageError::Parse(ParseError::Miss))
            };
            step = resume(src, &mut s, frame, reply);
        }
        if pending {
            assert!(matches!(step, Step::Done(Err(StageError::Pending(_)))));
            assert_eq!(s.log.checkpoint(), 1);
        } else {
            assert!(matches!(
                step,
                Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                    offset: 16
                })))
            ));
        }
    }

    #[test]
    fn every_operand_miss_cuts_at_extends_and_pending_restores_the_parent_prefix() {
        for at in 0..3 {
            interrupt(at, false);
            interrupt(at, true);
        }
    }
}
