use super::groups_static::{self, Query};
use super::{ClassFrame, Frame, Reply, Step, cursor, failed, object_marks, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::jump;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Phase {
    Bang,
    Annotation,
    Initializer,
}

pub(super) struct Head {
    saved: usize,
    q: Request,
    binding: Parsed,
    question: Option<Span>,
    bang: Option<NodeId>,
    ty: Option<NodeId>,
}

pub(super) fn start(state: &Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    Step::Call(
        Rule::Node(NodeRule::PropertyName),
        q,
        Frame::Classes(Box::new(ClassFrame::FieldName(saved, q))),
    )
}

fn child(mut q: Request, phase: Phase) -> Request {
    if matches!(phase, Phase::Initializer) {
        q.context.yield_context = false;
        q.context.await_context = false;
        q.context.allow_in = true;
    }
    q
}

fn field(head: Head, phase: Phase) -> Step {
    let target = match phase {
        Phase::Bang => NodeRule::DefiniteAssignment,
        Phase::Annotation => NodeRule::Annotation,
        Phase::Initializer => NodeRule::Initializer,
    };
    Step::Call(
        Rule::Node(target),
        child(head.q, phase),
        Frame::Classes(Box::new(ClassFrame::Field(head, phase))),
    )
}

pub(super) fn after_name(
    src: Input<'_, '_>,
    state: &mut Parser,
    saved: usize,
    q: Request,
    reply: Reply,
) -> Step {
    let binding = match reply {
        Ok(Value::Node(binding)) => binding,
        other => return Step::Done(other),
    };
    let (question, pos) =
        match object_marks::marker(src, state, binding.span.stop, TokenKind::Question, true) {
            Ok(x) => x,
            Err(e) => return failed(e),
        };
    let head = Head {
        saved,
        q: Request { pos, ..q },
        question,
        binding,
        bang: None,
        ty: None,
    };
    if question.is_none() {
        field(head, Phase::Bang)
    } else {
        field(head, Phase::Annotation)
    }
}

fn advance(
    src: Input<'_, '_>,
    state: &mut Parser,
    mut head: Head,
    phase: Phase,
    item: Option<NodeId>,
) -> Step {
    match phase {
        Phase::Bang => {
            head.bang = item;
            field(head, Phase::Annotation)
        }
        Phase::Annotation => {
            head.ty = item;
            field(head, Phase::Initializer)
        }
        Phase::Initializer => finish(src, state, &head, item),
    }
}

pub(super) fn after_field(
    src: Input<'_, '_>,
    state: &mut Parser,
    mut head: Head,
    phase: Phase,
    reply: Reply,
) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => advance(src, state, head, phase, None),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        Err(e) => Step::Done(Err(e)),
        Ok(x) => match cursor::unpack(&x) {
            Some(item) => {
                head.q.pos = item.stop;
                advance(src, state, head, phase, Some(item.node.id))
            }
            None => Step::Done(Ok(x)),
        },
    }
}

fn issue(state: &Parser, head: &Head, init: Option<NodeId>, next: &Token) -> Option<usize> {
    if head.q.context.type_probe {
        return None;
    }
    if next.kind == TokenKind::LeftParen {
        return Some(next.span.start);
    }
    if next.kind == TokenKind::At && !next.preceding_line_break() {
        return Some(next.span.start);
    }
    if groups_static::selected(state, head.binding.id, Query::Identifier)
        && head.ty.is_none()
        && init.is_none()
        && !jump::ends_statement(next)
    {
        return Some(head.binding.span.start);
    }
    None
}

fn finish(src: Input<'_, '_>, state: &mut Parser, head: &Head, init: Option<NodeId>) -> Step {
    let next = match scan(src, head.q.pos, Goal::Normal, state.mode) {
        Ok(next) => next,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if let Some(offset) = issue(state, head, init, &next) {
        return failed(ParseError::SyntaxError { offset });
    }
    let stop = match jump::read_checked_stop(src, state, head.q) {
        Ok(stop) => stop,
        Err(e) => return failed(e),
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.binding.span.start,
                stop,
            },
            context: head.q.context,
            kind: Kind::PropertyDeclaration {
                name: head.binding.id,
                question: head.question,
                bang: head.bang,
                ty: head.ty,
                init,
            },
        },
    )
}
