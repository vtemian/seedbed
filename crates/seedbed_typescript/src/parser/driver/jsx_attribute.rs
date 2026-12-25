use super::import_token::{self, Mode};
use super::{Frame, JsxFrame, Reply, Step, failed, missing_expression, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, JsxEntry, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use alloc::boxed::Box;

use crate::token::TokenKind;

#[derive(Clone, Copy)]
pub(super) struct Head {
    saved: usize,
    name: Parsed,
    context: Context,
    pos: usize,
}

fn finish(state: &mut Parser, head: Head, value: Option<NodeId>, stop: usize) -> Step {
    publish(
        state,
        Node {
            span: Span {
                start: head.name.span.start,
                stop,
            },
            context: head.context,
            kind: Kind::JsxAttribute(head.name.id, value),
        },
    )
}

pub(super) fn after_name(
    src: Input<'_, '_>,
    state: &mut Parser,
    saved: usize,
    q: Request,
    reply: Reply,
) -> Step {
    let name = match reply {
        Ok(Value::Node(name)) => name,
        other => return Step::Done(other),
    };
    let stop = name.span.stop;
    let context = q.context;
    let at = match import_token::take(src, state, stop, TokenKind::Equal, Mode::Token) {
        Ok(span) => span.stop,
        Err(ParseError::Miss) => {
            let head = Head {
                saved,
                name,
                context,
                pos: stop,
            };
            return finish(state, head, None, stop);
        }
        Err(e) => return failed(e),
    };
    let head = Head {
        saved,
        name,
        context,
        pos: at,
    };
    Step::Call(
        Rule::Node(NodeRule::JsxAttributeValue),
        Request {
            pos: at,
            context: Context {
                jsx_entry: JsxEntry::Attribute,
                ..context
            },
            ..q
        },
        Frame::Jsx(Box::new(JsxFrame::AttributeValue(head))),
    )
}

pub(super) fn after_value(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(v)) => finish(state, head, Some(v.id), v.span.stop),
        Err(StageError::Parse(ParseError::Miss)) => missing_expression(src, state, head.pos),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}
