use super::{Frame, Reply, Step, TypeFrame, cursor, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;

pub(super) struct Key {
    saved: usize,
    context: Context,
    parsed: Parsed,
}

pub(super) enum Phase {
    Key(Request, usize),
    Value(Key),
}

pub(super) fn named(state: &Parser, q: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::PropertyName),
        q,
        Frame::Types(TypeFrame::Enumeration(Phase::Key(
            q,
            state.log.checkpoint(),
        ))),
    )
}

fn after_key(q: Request, saved: usize, reply: Reply) -> Step {
    let Ok(Value::Node(parsed)) = reply else {
        return Step::Done(reply);
    };
    let child = Request {
        pos: parsed.span.stop,
        depth: q.depth,
        context: Context {
            allow_in: true,
            ..q.context
        },
    };
    let key = Key {
        saved,
        context: q.context,
        parsed,
    };
    Step::Call(
        Rule::Node(NodeRule::Initializer),
        child,
        Frame::Types(TypeFrame::Enumeration(Phase::Value(key))),
    )
}

fn emit(state: &mut Parser, key: Key, value: Option<NodeId>, stop: usize) -> Step {
    publish(
        state,
        Node {
            span: Span {
                start: key.parsed.span.start,
                stop,
            },
            context: key.context,
            kind: Kind::EnumMember(key.parsed.id, value),
        },
    )
}

fn after_value(state: &mut Parser, key: Key, reply: Reply) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => emit(state, key, Some(item.node.id), item.stop),
            None => Step::Done(Ok(value)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            let stop = key.parsed.span.stop;
            emit(state, key, None, stop)
        }
        Err(StageError::Pending(target)) => pending(state, key.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn resume(state: &mut Parser, phase: Phase, reply: Reply) -> Step {
    match phase {
        Phase::Key(q, saved) => after_key(q, saved, reply),
        Phase::Value(key) => after_value(state, key, reply),
    }
}
