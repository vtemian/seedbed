use super::jsx_key;
use super::{Frame, JsxFrame, Reply, Step, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Items, JsxEntry, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::reader::Input;
use crate::parser::rule::{ItemsRule, NodeRule, Rule};
use crate::text::Span;
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Target {
    Fragment,
    Element,
    Single,
}

#[derive(Clone, Copy)]
pub(super) struct Lead {
    q: Request,
    saved: usize,
}

#[derive(Clone, Copy)]
pub(super) struct Open {
    lead: Lead,
    tag: Parsed,
    name: Option<NodeId>,
}

pub(super) fn strip(q: Request) -> Request {
    if matches!(q.context.jsx_entry, JsxEntry::Parent(_)) {
        Request {
            context: Context {
                jsx_entry: JsxEntry::Child,
                ..q.context
            },
            ..q
        }
    } else {
        q
    }
}

pub(super) fn start(s: &Parser, q: Request, target: Target) -> Step {
    let rule = match target {
        Target::Fragment => NodeRule::JsxOpeningFragment,
        Target::Element | Target::Single => NodeRule::JsxOpeningElement,
    };
    let lead = Lead {
        q,
        saved: s.log.checkpoint(),
    };
    Step::Call(
        Rule::Node(rule),
        strip(q),
        Frame::Jsx(Box::new(JsxFrame::Pair(lead, target))),
    )
}

fn children(head: Open) -> Step {
    let jsx_entry = match head.name {
        Some(id) => JsxEntry::Parent(id),
        None => JsxEntry::Child,
    };
    let context = Context {
        jsx_entry,
        ..head.lead.q.context
    };
    let q = Request {
        pos: head.tag.span.stop,
        context,
        ..head.lead.q
    };
    Step::Call(
        Rule::Items(ItemsRule::JsxChildren),
        q,
        Frame::Jsx(Box::new(JsxFrame::Children(head))),
    )
}

pub(super) fn after_open(s: &mut Parser, lead: Lead, target: Target, reply: Reply) -> Step {
    let tag = match reply {
        Ok(Value::Node(n)) => n,
        other => return Step::Done(other),
    };
    if matches!(target, Target::Fragment) {
        return children(Open {
            lead,
            tag,
            name: None,
        });
    }
    if let Some(node) = s.node(tag.id) {
        if matches!(node.kind, Kind::JsxSelfClosingElement(..)) {
            return Step::Done(Ok(Value::Node(tag)));
        }
        if matches!(target, Target::Element)
            && let Kind::JsxOpeningElement(name, ..) = node.kind
        {
            return children(Open {
                lead,
                tag,
                name: Some(name),
            });
        }
    }
    s.log.rewind(lead.saved);
    failed(ParseError::Miss)
}

pub(super) fn after_children(s: &mut Parser, head: Open, reply: Reply) -> Step {
    match reply {
        Ok(Value::Items(xs)) => {
            let outer = head.lead.q;
            let (rule, context) = match head.name {
                Some(_) => (
                    NodeRule::JsxClosingElement,
                    Context {
                        jsx_entry: JsxEntry::Child,
                        ..outer.context
                    },
                ),
                None => (NodeRule::JsxClosingFragment, outer.context),
            };
            let q = Request {
                pos: xs.span.stop,
                context,
                ..outer
            };
            Step::Call(
                Rule::Node(rule),
                q,
                Frame::Jsx(Box::new(JsxFrame::Close(head, xs))),
            )
        }
        Err(StageError::Parse(ParseError::Miss)) => {
            s.log.rewind(head.lead.saved);
            failed(ParseError::Miss)
        }
        Err(StageError::Pending(target)) => pending(s, head.lead.saved, target),
        other => Step::Done(other),
    }
}

fn absent(s: &Parser, head: Open) -> Step {
    let offset = match head.name {
        Some(name) => match s.node(name) {
            Some(n) => n.span.start,
            None => head.tag.span.start,
        },
        None => head.lead.q.pos,
    };
    failed(ParseError::SyntaxError { offset })
}

fn parent_match(src: Input<'_, '_>, s: &Parser, head: Open, other: NodeId) -> bool {
    if let JsxEntry::Parent(parent) = head.lead.q.context.jsx_entry {
        jsx_key::equal(src.src, s, parent, other)
    } else {
        false
    }
}

fn mismatch(
    src: Input<'_, '_>,
    s: &Parser,
    head: Open,
    name: NodeId,
    close: Parsed,
) -> Option<usize> {
    if let Some(node) = s.node(close.id)
        && let Kind::JsxClosingElement(other) = node.kind
    {
        if jsx_key::equal(src.src, s, name, other) {
            return None;
        }
        if parent_match(src, s, head, other) {
            return Some(head.tag.span.start + 1);
        }
    }
    Some(close.span.start + 2)
}

pub(super) fn after_close(
    src: Input<'_, '_>,
    s: &mut Parser,
    head: Open,
    xs: Items,
    reply: Reply,
) -> Step {
    let close = match reply {
        Ok(Value::Node(n)) => n,
        Err(StageError::Parse(ParseError::Miss)) => return absent(s, head),
        Err(StageError::Pending(target)) => return pending(s, head.lead.saved, target),
        other => return Step::Done(other),
    };
    let kind = match head.name {
        None => Kind::JsxFragment(head.tag.id, xs, close.id),
        Some(name) => {
            if let Some(offset) = mismatch(src, s, head, name, close) {
                return failed(ParseError::SyntaxError { offset });
            }
            Kind::JsxElement(head.tag.id, xs, close.id)
        }
    };
    publish(
        s,
        Node {
            span: Span {
                start: head.tag.span.start,
                stop: close.span.stop,
            },
            context: strip(head.lead.q).context,
            kind,
        },
    )
}
