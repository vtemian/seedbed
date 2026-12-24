use crate::check::same_name;
use crate::parser::full::{Kind, NodeId, Parser};
use crate::text::Span;

pub(super) enum Part {
    Base(bool, Span),
    Step(bool, NodeId, Span),
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn suffix(s: &Parser, scope: bool, base: NodeId, name: NodeId) -> Option<Part> {
    let Some(n) = s.node(name) else {
        return None;
    };
    if matches!(n.kind, Kind::Identifier) {
        Some(Part::Step(scope, base, n.span))
    } else {
        None
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn part(s: &Parser, id: NodeId) -> Option<Part> {
    let Some(n) = s.node(id) else {
        return None;
    };
    if let Kind::JsxNamespacedName { namespace, name } = n.kind {
        return suffix(s, true, namespace, name);
    }
    if let Kind::PropertyAccessExpression { expression, name } = n.kind {
        return suffix(s, false, expression, name);
    }
    if matches!(n.kind, Kind::Identifier) {
        return Some(Part::Base(false, n.span));
    }
    if matches!(n.kind, Kind::ThisKeyword) {
        return Some(Part::Base(true, n.span));
    }
    None
}

fn spelling(src: &[u8], a: Span, b: Span) -> bool {
    a.start <= a.stop
        && a.stop <= src.len()
        && b.start <= b.stop
        && b.stop <= src.len()
        && same_name(src, a, b)
}

pub(super) fn equal(src: &[u8], s: &Parser, mut a: NodeId, mut b: NodeId) -> bool {
    loop {
        let (Some(left), Some(right)) = (part(s, a), part(s, b)) else {
            return false;
        };
        match (left, right) {
            (Part::Base(a_this, a_span), Part::Base(b_this, b_span)) => {
                return a_this == b_this && spelling(src, a_span, b_span);
            }
            (Part::Step(a_ns, left_id, a_span), Part::Step(b_ns, right_id, b_span)) => {
                if a_ns != b_ns
                    || !spelling(src, a_span, b_span)
                    || !left_id.before(a)
                    || !right_id.before(b)
                {
                    return false;
                }
                a = left_id;
                b = right_id;
            }
            (Part::Base(..), Part::Step(..)) | (Part::Step(..), Part::Base(..)) => return false,
        }
    }
}
