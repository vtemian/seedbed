use super::list::{self, Head};
use super::{Frame, JsxFrame, Reply, Step, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Part {
    Child,
    Spread,
    Name,
}

fn request(head: Head, part: Part, first: Option<usize>) -> Step {
    let rule = match part {
        Part::Child => NodeRule::JsxChild,
        Part::Spread => NodeRule::JsxSpreadAttribute,
        Part::Name => NodeRule::JsxAttribute,
    };
    let q = Request {
        pos: head.items.span.stop,
        depth: head.depth,
        context: head.context,
    };
    Step::Call(
        Rule::Node(rule),
        q,
        Frame::Jsx(Box::new(JsxFrame::List(head, part, first))),
    )
}

pub(super) fn start(state: &Parser, q: Request, part: Part) -> Step {
    let span = Span {
        start: q.pos,
        stop: q.pos,
    };
    request(list::begin(state.log.checkpoint(), q, span), part, None)
}

fn finish(state: &mut Parser, head: Head, part: Part, first: Option<usize>) -> Step {
    match part {
        Part::Child => Step::Done(Ok(Value::Items(head.items))),
        Part::Spread => request(head, Part::Name, first),
        Part::Name => publish(
            state,
            Node {
                span: Span {
                    start: match first {
                        Some(pos) => pos,
                        None => head.start,
                    },
                    stop: head.items.span.stop,
                },
                context: head.context,
                kind: Kind::JsxAttributes(head.items),
            },
        ),
    }
}

pub(super) fn after_item(
    state: &mut Parser,
    head: Head,
    part: Part,
    first: Option<usize>,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(item)) => {
            let next = match part {
                Part::Child => Part::Child,
                Part::Spread | Part::Name => Part::Spread,
            };
            let start = match first {
                Some(pos) => pos,
                None => item.span.start,
            };
            request(
                list::append(head, item, item.span.stop, false),
                next,
                Some(start),
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => finish(state, head, part, first),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}
