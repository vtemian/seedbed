use super::groups::{self, Head, Target};
use super::{Frame, Reply, SignatureFrame, Step, failed, object_data, object_function};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Items, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::token::Goal;
use alloc::boxed::Box;

pub(super) enum Candidate {
    Getter,
    Setter,
    Method,
}

enum Origin {
    Accessor(bool),
    Method(usize),
    Data(usize),
}

pub(super) struct Start {
    saved: usize,
    origin: Origin,
}

pub(super) fn after_groups(
    src: Input<'_, '_>,
    state: &mut Parser,
    inner: Request,
    entry: &Start,
    mods: Option<Items>,
) -> Step {
    let pos = match &mods {
        Some(items) => items.span.stop,
        None => inner.pos,
    };
    let q = Request { pos, ..inner };
    let saved = entry.saved;
    match entry.origin {
        Origin::Accessor(getter) => object_function::accessor(src, state, q, (saved, getter), mods),
        Origin::Method(start) => object_function::method(src, state, q, (saved, start), mods),
        Origin::Data(start) => object_data::start(state, q, saved, start, mods),
    }
}

fn begin(src: Input<'_, '_>, state: &mut Parser, q: Request, origin: Origin) -> Step {
    let saved = state.log.checkpoint();
    let grouped = matches!(origin, Origin::Data(_)) || q.context.class_member.is_none();
    let entry = Start { saved, origin };
    if grouped {
        groups::begin(Head {
            saved,
            inner: q,
            target: Target::Object(entry),
        })
    } else {
        after_groups(src, state, q, &entry, None)
    }
}

pub(super) fn accessor(src: Input<'_, '_>, state: &mut Parser, q: Request, getter: bool) -> Step {
    begin(src, state, q, Origin::Accessor(getter))
}

pub(super) fn method(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(first) => begin(src, state, q, Origin::Method(first.span.start)),
        Err(e) => failed(ParseError::Lexical(e)),
    }
}

fn data(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(first) => begin(src, state, q, Origin::Data(first.span.start)),
        Err(e) => failed(ParseError::Lexical(e)),
    }
}

fn try_member(q: Request, candidate: Candidate) -> Step {
    let mut child = q;
    child.context.class_member = None;
    let rule = match candidate {
        Candidate::Getter => NodeRule::GetAccessor,
        Candidate::Setter => NodeRule::SetAccessor,
        Candidate::Method => NodeRule::MethodDeclaration,
    };
    Step::Call(
        Rule::Node(rule),
        child,
        Frame::Signatures(Box::new(SignatureFrame::Candidate(q, candidate))),
    )
}

pub(super) fn fallback(q: Request) -> Step {
    try_member(q, Candidate::Getter)
}

pub(super) fn after_member(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    candidate: &Candidate,
    reply: Reply,
) -> Step {
    if !matches!(reply, Err(StageError::Parse(ParseError::Miss))) {
        return Step::Done(reply);
    }
    match candidate {
        Candidate::Getter => try_member(q, Candidate::Setter),
        Candidate::Setter => try_member(q, Candidate::Method),
        Candidate::Method => data(src, state, q),
    }
}
