use super::list::{self, Head};
use super::{Frame, Reply, StatementFrame, Step, pending};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;

fn request(head: Head) -> Step {
    let child = Request {
        pos: head.items.span.stop,
        depth: head.depth,
        context: head.context,
    };
    Step::Call(
        Rule::Node(NodeRule::StatementListItem),
        child,
        Frame::Statements(StatementFrame::List(head)),
    )
}

pub(super) fn start(state: &Parser, inner: Request) -> Step {
    let start = Span {
        start: inner.pos,
        stop: inner.pos,
    };
    request(list::begin(state.log.checkpoint(), inner, start))
}

pub(super) fn after_item(state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(item)) => request(list::append(head, item, item.span.stop, false)),
        Err(StageError::Parse(ParseError::Miss)) => Step::Done(Ok(Value::Items(head.items))),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}
