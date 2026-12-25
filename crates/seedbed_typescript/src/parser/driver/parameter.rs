use super::groups::Head;
use super::{Frame, ParameterFrame, Reply, Step, failed, parameter_binding, pending, publish};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Items, Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

pub(super) struct Front {
    pub(super) saved: usize,
    pub(super) mods: Option<Items>,
    pub(super) first: usize,
}

fn lead(context: Context, kind: TokenKind) -> bool {
    context.type_probe
        || NameRole::Ordinary.accepts(kind)
        || kind == TokenKind::LeftBracket
        || kind == TokenKind::LeftBrace
        || kind == TokenKind::KwThis
        || kind == TokenKind::Ellipsis
}

pub(super) fn start_byte(state: &Parser, items: &Items) -> usize {
    match state.node(items.values[0]) {
        Some(node) => node.span.start,
        None => items.span.start,
    }
}

fn request(q: Request, front: Front) -> Step {
    Step::Call(
        Rule::Node(NodeRule::ThisParameter),
        q,
        Frame::Parameters(Box::new(ParameterFrame::ParameterThis(q, front))),
    )
}

pub(super) fn after_groups(
    src: Input<'_, '_>,
    state: &Parser,
    head: &Head,
    mods: Option<Items>,
) -> Step {
    let saved = head.saved;
    let q = head.inner;
    let Some(items) = mods else {
        return request(
            q,
            Front {
                saved,
                mods: None,
                first: q.pos,
            },
        );
    };
    let pos = items.span.stop;
    let t = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if !lead(q.context, t.kind) {
        let offset = if t.kind == TokenKind::Eof {
            pos
        } else {
            t.span.start
        };
        return failed(ParseError::SyntaxError { offset });
    }
    let first = start_byte(state, &items);
    request(
        Request { pos, ..q },
        Front {
            saved,
            mods: Some(items),
            first,
        },
    )
}

pub(super) fn after_this(state: &mut Parser, q: Request, front: Front, reply: Reply) -> Step {
    let value = match reply {
        Ok(Value::Node(value)) => value,
        Err(StageError::Parse(ParseError::Miss)) => return parameter_binding::start(q, front),
        Err(StageError::Pending(target)) => return pending(state, front.saved, target),
        other => return Step::Done(other),
    };
    let Some(modifiers) = front.mods else {
        return Step::Done(Ok(Value::Node(value)));
    };
    if !q.context.type_probe {
        return failed(ParseError::SyntaxError {
            offset: modifiers.span.start,
        });
    }
    publish(
        state,
        Node {
            span: Span {
                start: front.first,
                stop: value.span.stop,
            },
            context: q.context,
            kind: Kind::ModifiedParameter {
                modifiers,
                value: value.id,
            },
        },
    )
}
