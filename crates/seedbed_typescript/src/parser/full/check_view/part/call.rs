use super::{Access, Field, Handle, Header, Items, Kind, Node, NodeId, Parser, Tag};
use super::{borrowed, handle, info, many, one};

pub(super) fn header(n: &Node, action: &Access) -> Header {
    let tag = match action {
        Access::Call(..) => Tag::CallExpression,
        Access::Tagged(..) => Tag::TaggedTemplateExpression,
        Access::Property(_) => Tag::PropertyAccessExpression,
        Access::Element(_) => Tag::ElementAccessExpression,
        Access::NonNull => Tag::NonNullExpression,
    };
    let mut h = info(n, tag);
    h.flags.optional_chain = true;
    h
}

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Only the delegated layout family is handled here"
)]
fn target<'a>(
    state: &'a Parser,
    head: NodeId,
    question: Option<NodeId>,
    types: Option<&'a Items>,
) -> (NodeId, Option<&'a Items>) {
    if let Some(ts) = types {
        return (head, Some(ts));
    }
    if question.is_some() {
        return (head, None);
    }
    let Some(node) = state.node(head) else {
        return (head, None);
    };
    match &node.kind {
        Kind::ExpressionWithTypeArguments(expr, args) => (*expr, Some(args)),
        Kind::HeritageBase(expr) => (*expr, None),
        _ => (head, None),
    }
}

fn action<'a>(
    state: &'a Parser,
    head: NodeId,
    question: Option<NodeId>,
    suffix: &'a Access,
    slot: usize,
) -> Option<Field<'a>> {
    match suffix {
        Access::Call(types, args) => {
            let (expr, list) = target(state, head, question, borrowed(types));
            match slot {
                0 => Some(one(10, Some(Handle::Arena(expr)))),
                1 => Some(one(11, handle(question))),
                2 => Some(many(12, list)),
                3 => Some(many(13, Some(args))),
                _ => None,
            }
        }
        Access::Tagged(types, template) => {
            let (expr, list) = target(state, head, question, borrowed(types));
            match slot {
                0 => Some(one(14, Some(Handle::Arena(expr)))),
                1 => Some(one(11, handle(question))),
                2 => Some(many(12, list)),
                3 => Some(one(15, Some(Handle::Arena(*template)))),
                _ => None,
            }
        }
        Access::Property(key) | Access::Element(key) => match slot {
            0 => Some(one(10, Some(Handle::Arena(head)))),
            1 => Some(one(11, handle(question))),
            2 => {
                let role = if matches!(suffix, Access::Property(_)) {
                    4
                } else {
                    16
                };
                Some(one(role, Some(Handle::Arena(*key))))
            }
            _ => None,
        },
        Access::NonNull => match slot {
            0 => Some(one(10, Some(Handle::Arena(head)))),
            _ => None,
        },
    }
}

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Only the delegated layout family is handled here"
)]
pub(super) fn read<'a>(state: &'a Parser, kind: &'a Kind, slot: usize) -> Option<Field<'a>> {
    match kind {
        Kind::Optional(head, question, suffix) => action(state, *head, *question, suffix, slot),
        Kind::CallExpression(head, args) => {
            let (expr, list) = target(state, *head, None, None);
            match slot {
                0 => Some(one(10, Some(Handle::Arena(expr)))),
                1 => Some(one(11, None)),
                2 => Some(many(12, list)),
                3 => Some(many(13, Some(args))),
                _ => None,
            }
        }
        Kind::TaggedTemplateExpression(head, template) => {
            let (expr, list) = target(state, *head, None, None);
            match slot {
                0 => Some(one(14, Some(Handle::Arena(expr)))),
                1 => Some(one(11, None)),
                2 => Some(many(12, list)),
                3 => Some(one(15, Some(Handle::Arena(*template)))),
                _ => None,
            }
        }
        Kind::NewExpression(head, args) => {
            let (expr, list) = target(state, *head, None, None);
            match slot {
                0 => Some(one(10, Some(Handle::Arena(expr)))),
                1 => Some(many(12, list)),
                2 => Some(many(13, borrowed(args))),
                _ => None,
            }
        }
        _ => None,
    }
}
