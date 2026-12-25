use super::groups::{self, Head, Target};
use super::groups_static::{self, Query};
use super::parameter::{Front, start_byte};
use super::{ClassFrame, Frame, Reply, Step, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{ClassMemberFlags, Items, Kind, Node, Parsed, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Phase {
    Static,
    Getter,
    Setter,
    Constructor,
    Index,
    Method,
    Accessor,
    Property,
}

pub(super) fn start(q: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::SemicolonElement),
        q,
        Frame::Classes(Box::new(ClassFrame::Empty(q))),
    )
}

pub(super) fn after_empty(state: &Parser, q: Request, reply: Reply) -> Step {
    if !matches!(reply, Err(StageError::Parse(ParseError::Miss))) {
        return Step::Done(reply);
    }
    groups::begin(Head {
        inner: q,
        saved: state.log.checkpoint(),
        target: Target::ClassElement,
    })
}

fn child(mut q: Request, phase: Phase) -> Request {
    if !matches!(phase, Phase::Method | Phase::Property | Phase::Accessor) {
        return q;
    }
    if let Some(flags) = q.context.class_member {
        q.context.ambient = q.context.ambient || flags.declared;
    }
    q
}

fn request(q: Request, front: Front, phase: Phase) -> Step {
    let target = match phase {
        Phase::Static => NodeRule::StaticBlock,
        Phase::Getter => NodeRule::GetAccessor,
        Phase::Setter => NodeRule::SetAccessor,
        Phase::Constructor => NodeRule::ConstructorDeclaration,
        Phase::Index => NodeRule::IndexSignature,
        Phase::Method => NodeRule::MethodDeclaration,
        Phase::Accessor => NodeRule::AutoAccessor,
        Phase::Property => NodeRule::PropertyDeclaration,
    };
    Step::Call(
        Rule::Node(target),
        child(q, phase),
        Frame::Classes(Box::new(ClassFrame::Member(q, front, phase))),
    )
}

#[expect(clippy::ref_option, reason = "Aeneas does not model Option::as_ref")]
fn flags(state: &Parser, mods: &Option<Items>) -> ClassMemberFlags {
    match mods {
        None => ClassMemberFlags {
            is_async: false,
            declared: false,
            accessor: false,
        },
        Some(items) => ClassMemberFlags {
            is_async: groups_static::any(state, items, Query::Async),
            declared: groups_static::any(state, items, Query::Declare),
            accessor: groups_static::any(state, items, Query::Accessor),
        },
    }
}

pub(super) fn after_groups(
    state: &Parser,
    mut q: Request,
    saved: usize,
    mods: Option<Items>,
) -> Step {
    q.context.class_member = Some(flags(state, &mods));
    let first = match &mods {
        Some(items) => {
            q.pos = items.span.stop;
            start_byte(state, items)
        }
        None => q.pos,
    };
    request(q, Front { saved, mods, first }, Phase::Static)
}

fn wrap(state: &mut Parser, q: Request, front: Front, item: Parsed) -> Step {
    match front.mods {
        None => Step::Done(Ok(Value::Node(item))),
        Some(mods) => publish(
            state,
            Node {
                span: Span {
                    start: front.first,
                    stop: item.span.stop,
                },
                context: q.context,
                kind: Kind::ModifiedClassMember(mods, item.id),
            },
        ),
    }
}

fn last(q: Request) -> Phase {
    match q.context.class_member {
        Some(flags) if flags.accessor => Phase::Accessor,
        Some(_) | None => Phase::Property,
    }
}

pub(super) fn after_body(
    state: &mut Parser,
    q: Request,
    front: Front,
    phase: Phase,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(item)) => wrap(state, child(q, phase), front, item),
        Err(StageError::Parse(ParseError::Miss)) => match phase {
            Phase::Static => request(q, front, Phase::Getter),
            Phase::Getter => request(q, front, Phase::Setter),
            Phase::Setter => request(q, front, Phase::Constructor),
            Phase::Constructor => request(q, front, Phase::Index),
            Phase::Index => request(q, front, Phase::Method),
            Phase::Method => request(q, front, last(q)),
            Phase::Accessor | Phase::Property => {
                state.log.rewind(front.saved);
                failed(ParseError::Miss)
            }
        },
        Err(StageError::Pending(target)) => pending(state, front.saved, target),
        other => Step::Done(other),
    }
}
