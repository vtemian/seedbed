use super::{Frame, Reply, SignatureFrame, Step, cursor, failed, pending, publish, signature};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

pub(super) struct Head {
    q: Request,
    saved: usize,
    key: Parsed,
    question: Option<NodeId>,
}

pub(super) enum Phase {
    Key(Request, usize),
    Annotation(Head),
    Initializer(Head, Option<NodeId>),
}

fn finish(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: &Head,
    ty: Option<NodeId>,
    init: Option<NodeId>,
) -> Step {
    let end = match signature::stop(src, state, head.q) {
        Ok(stop) => stop,
        Err(e) => return failed(e),
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.key.span.start,
                stop: end,
            },
            context: head.q.context,
            kind: Kind::PropertySignature(head.key.id, head.question, ty, init),
        },
    )
}

fn after_init(
    src: Input<'_, '_>,
    state: &mut Parser,
    mut head: Head,
    ty: Option<NodeId>,
    reply: Reply,
) -> Step {
    match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(item) => {
                head.q.pos = item.stop;
                finish(src, state, &head, ty, Some(item.node.id))
            }
            None => Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => finish(src, state, &head, ty, None),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

fn initializer(head: Head, ty: Option<NodeId>) -> Step {
    Step::Call(
        Rule::Node(NodeRule::Initializer),
        head.q,
        Frame::Signatures(Box::new(SignatureFrame::Named(Phase::Initializer(
            head, ty,
        )))),
    )
}

fn after_annotation(state: &mut Parser, mut head: Head, reply: Reply) -> Step {
    match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(item) => {
                head.q.pos = item.stop;
                initializer(head, Some(item.node.id))
            }
            None => Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => initializer(head, None),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

fn select(state: &Parser, head: Head, kind: TokenKind) -> Step {
    if signature::ahead(kind) {
        let owner = signature::Owner::Method(head.key.id, head.question);
        signature::tail(state, head.q, owner, head.key.span.start, head.saved)
    } else {
        Step::Call(
            Rule::Node(NodeRule::Annotation),
            head.q,
            Frame::Signatures(Box::new(SignatureFrame::Named(Phase::Annotation(head)))),
        )
    }
}

fn question(src: Input<'_, '_>, state: &mut Parser, mut head: Head) -> Step {
    let item = match scan(src, head.q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != TokenKind::Question {
        return select(state, head, item.kind);
    }
    let marker = match record(state, head.q.context, item, Kind::QuestionToken) {
        Ok(n) => n,
        Err(e) => return failed(e),
    };
    head.q.pos = marker.span.stop;
    head.question = Some(marker.id);
    match scan(src, head.q.pos, Goal::Normal, state.mode) {
        Ok(t) => select(state, head, t.kind),
        Err(e) => failed(ParseError::Lexical(e)),
    }
}

pub(super) fn start(state: &Parser, q: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::PropertyName),
        q,
        Frame::Signatures(Box::new(SignatureFrame::Named(Phase::Key(
            q,
            state.log.checkpoint(),
        )))),
    )
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, phase: Phase, reply: Reply) -> Step {
    match phase {
        Phase::Key(q, saved) => match reply {
            Ok(Value::Node(key)) => {
                let head = Head {
                    q: Request {
                        pos: key.span.stop,
                        ..q
                    },
                    saved,
                    key,
                    question: None,
                };
                question(src, state, head)
            }
            other => Step::Done(other),
        },
        Phase::Annotation(head) => after_annotation(state, head, reply),
        Phase::Initializer(head, ty) => after_init(src, state, head, ty, reply),
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    const NAMED: Rule = Rule::Node(NodeRule::NamedSignature);

    fn request() -> Request {
        Request {
            pos: 0,
            depth: 64,
            context: Context::root(),
        }
    }

    #[test]
    fn method_and_property_own_their_terminators() {
        for src in ["m?<T>(x: T): T;", "p?: T,", "v\nw"] {
            let mut s = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(n)) = probe_incremental(src.as_bytes(), &mut s, request(), NAMED)
            else {
                panic!("expected a named signature for {src}")
            };
            let kind = &s.node(n.id).unwrap().kind;
            if src.starts_with('m') {
                assert!(matches!(
                    kind,
                    Kind::MethodSignature(_, Some(_), Some(_), _, Some(_))
                ));
            } else if src.starts_with('p') {
                assert!(matches!(
                    kind,
                    Kind::PropertySignature(_, Some(_), Some(_), None)
                ));
            } else {
                assert!(matches!(kind, Kind::PropertySignature(_, None, None, None)));
            }
            assert_eq!(
                n.span.stop,
                if src.starts_with('v') { 1 } else { src.len() }
            );
        }
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"x y", &mut s, request(), NAMED),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 2 }))
        ));
    }

    #[test]
    fn probe_follows_annotation_and_initializer_cursors() {
        let mut q = request();
        q.context.type_probe = true;
        let src = b"x: .a = y as .b;";
        let mut s = Parser::empty(Mode::Ts);
        let Ok(Value::Node(p)) = probe_incremental(src, &mut s, q, NAMED) else {
            panic!("expected a property signature")
        };
        let Kind::PropertySignature(_, _, Some(ty), Some(init)) = s.node(p.id).unwrap().kind else {
            panic!("expected both property fields")
        };
        assert_eq!(s.node(ty).unwrap().span.stop, 2);
        assert_eq!(s.node(init).unwrap().span.stop, 12);
        assert_eq!(p.span.stop, src.len());
    }

    #[test]
    fn omitted_optional_fields_still_consume_child_depth() {
        let mut q = request();
        q.depth = 1;
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"x", &mut s, q, NAMED),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }
}
