use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::{annotation_context, target_version, typing_places};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const NON_PEP604_UNION: Rule = Rule {
    name: "non-pep604-annotation-union",
    summary: "a union written with Union",
    advice: "write it with |",
    origin: Origin::Ruff("UP007"),
    exempt_roles: &[],
    check: Check::File(check_union),
};

pub(super) const NON_PEP604_OPTIONAL: Rule = Rule {
    name: "non-pep604-annotation-optional",
    summary: "an optional type written with Optional",
    advice: "write it as X | None",
    origin: Origin::Ruff("UP045"),
    exempt_roles: &[],
    check: Check::File(check_optional),
};

#[derive(Clone, Copy)]
enum Operator {
    Union,
    Optional,
}

#[derive(Clone, Copy)]
enum Reach {
    Everywhere,
    Annotations,
}

fn check_union(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, Operator::Union, found);
}

fn check_optional(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, Operator::Optional, found);
}

fn reach(file: &FileContext<'_>) -> Option<Reach> {
    if target_version::is_stub(file) || target_version::targets(file, 10) {
        return Some(Reach::Everywhere);
    }
    let later =
        target_version::targets(file, 7) && target_version::has_future_annotations(file.ast);
    later.then_some(Reach::Annotations)
}

fn check(file: &FileContext<'_>, operator: Operator, found: &mut Diagnostics) {
    let Some(reach) = reach(file) else {
        return;
    };
    let (member, message) = match operator {
        Operator::Union => ("Union", "use `X | Y` for type annotations"),
        Operator::Optional => ("Optional", "use `X | None` for type annotations"),
    };
    for place in typing_places::places(file, &[NodeType::Subscript]) {
        let ast = typing_places::tree(file, place);
        let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = ast.kind(place.node) else {
            continue;
        };
        let value = Place {
            node: *value,
            ..place
        };
        if typing_places::is_typing(file, value, member)
            && is_reached(file, place, reach)
            && can_be_rewritten(file, (place, *slice))
        {
            found.push_range(
                &file.place,
                typing_places::range(file, place),
                message.to_owned(),
            );
        }
    }
}

fn is_reached(file: &FileContext<'_>, place: Place, reach: Reach) -> bool {
    match reach {
        Reach::Everywhere => true,
        Reach::Annotations => {
            place.quoted.is_some() || annotation_context::annotation_of(file, place.node).is_some()
        }
    }
}

fn can_be_rewritten(file: &FileContext<'_>, (place, slice): (Place, NodeId)) -> bool {
    let ast = typing_places::tree(file, place);
    if holds_text(ast, slice) && !annotation_context::is_typing_context(file, place) {
        return false;
    }
    if holds(ast, slice, is_starred) {
        return false;
    }
    !elements(ast, slice).iter().any(|element| {
        let element = Place {
            node: *element,
            ..place
        };
        typing_places::is_typing(file, element, "NamedTuple")
    })
}

fn elements(ast: &Ast, slice: NodeId) -> Vec<NodeId> {
    if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(slice) {
        return ast.list(*elts).to_vec();
    }
    vec![slice]
}

fn holds_text(ast: &Ast, slice: NodeId) -> bool {
    holds(ast, slice, |ast, node| {
        matches!(ast.constant(node), Some(Constant::Text(_)))
    })
}

fn is_starred(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Starred { .. }))
}

fn holds(ast: &Ast, slice: NodeId, wanted: fn(&Ast, NodeId) -> bool) -> bool {
    let mut waiting = vec![slice];
    while let Some(node) = waiting.pop() {
        if wanted(ast, node) {
            return true;
        }
        if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(node) {
            waiting.extend_from_slice(ast.list(*elts));
        }
    }
    false
}
