use seedbed_python::{Expr, NodeId, NodeKind, Operator};
use seedbed_python_semantic::Place;

use crate::ruff::typing_places;
use crate::run::FileContext;

pub(super) fn bit_or(file: &FileContext<'_>, place: Place) -> Option<(NodeId, NodeId)> {
    let NodeKind::Expr(Expr::BinOp {
        left,
        op: Operator::BitOr,
        right,
    }) = typing_places::tree(file, place).kind(place.node)
    else {
        return None;
    };
    Some((*left, *right))
}

pub(super) fn subscript_of(file: &FileContext<'_>, place: Place, member: &str) -> Option<NodeId> {
    let NodeKind::Expr(Expr::Subscript { value, slice, .. }) =
        typing_places::tree(file, place).kind(place.node)
    else {
        return None;
    };
    let value = Place {
        node: *value,
        ..place
    };
    typing_places::is_typing(file, value, member).then_some(*slice)
}

pub(super) fn tuple_elements(
    file: &FileContext<'_>,
    place: Place,
    node: NodeId,
) -> Option<Vec<NodeId>> {
    let NodeKind::Expr(Expr::Tuple { elts, .. }) = typing_places::tree(file, place).kind(node)
    else {
        return None;
    };
    Some(typing_places::tree(file, place).list(*elts).to_vec())
}

pub(super) fn leaves(file: &FileContext<'_>, place: Place) -> Vec<NodeId> {
    let mut found = Vec::new();
    let mut waiting = vec![(place.node, true)];
    while let Some((node, is_root)) = waiting.pop() {
        let at = Place { node, ..place };
        if let Some((left, right)) = bit_or(file, at) {
            waiting.push((right, false));
            waiting.push((left, false));
        } else if let Some(slice) = subscript_of(file, at, "Union") {
            let elements = tuple_elements(file, at, slice).unwrap_or_else(|| vec![slice]);
            waiting.extend(elements.iter().rev().map(|element| (*element, false)));
        } else if !is_root {
            found.push(node);
        }
    }
    found
}

pub(super) fn is_nested(file: &FileContext<'_>, place: Place, member: &str) -> bool {
    let ast = typing_places::tree(file, place);
    let Some(mut parent) = ast.parent(place.node) else {
        return false;
    };
    if member == "Union"
        && bit_or(
            file,
            Place {
                node: parent,
                ..place
            },
        )
        .is_some()
    {
        return true;
    }
    if matches!(ast.kind(parent), NodeKind::Expr(Expr::Tuple { .. })) {
        let Some(above) = ast.parent(parent) else {
            return false;
        };
        parent = above;
    }
    let above = Place {
        node: parent,
        ..place
    };
    subscript_of(file, above, member).is_some()
}
