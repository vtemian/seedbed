use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::{typing_places, union_members};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const NEVER_UNION: Rule = Rule {
    name: "never-union",
    summary: "Never or NoReturn as a member of a union",
    advice: "drop it from the union",
    origin: Origin::Ruff("RUF020"),
    exempt_roles: &[],
    check: Check::File(check_never),
};

pub(super) const NONE_NOT_AT_END: Rule = Rule {
    name: "none-not-at-end-of-union",
    summary: "None written before the end of a union",
    advice: "write None last",
    origin: Origin::Ruff("RUF036"),
    exempt_roles: &[],
    check: Check::File(check_none),
};

pub(super) const NESTED_LITERAL: Rule = Rule {
    name: "unnecessary-nested-literal",
    summary: "a Literal nested in a Literal",
    advice: "write the values in one Literal",
    origin: Origin::Ruff("RUF041"),
    exempt_roles: &[],
    check: Check::File(check_nested_literal),
};

const UNIONS: &[NodeType] = &[NodeType::BinOp, NodeType::Subscript];

fn check_never(file: &FileContext<'_>, found: &mut Diagnostics) {
    for place in typing_places::places(file, UNIONS) {
        for member in union_of(file, place) {
            report_never(
                file,
                Place {
                    node: member,
                    ..place
                },
                found,
            );
        }
    }
}

fn union_of(file: &FileContext<'_>, place: Place) -> Vec<NodeId> {
    if let Some((left, right)) = union_members::bit_or(file, place) {
        return vec![left, right];
    }
    let Some(slice) = union_members::subscript_of(file, place, "Union") else {
        return Vec::new();
    };
    let elements = union_members::tuple_elements(file, place, slice).unwrap_or_default();
    if elements.len() < 2 {
        return Vec::new();
    }
    elements
}

fn report_never(file: &FileContext<'_>, member: Place, found: &mut Diagnostics) {
    for name in ["Never", "NoReturn"] {
        if typing_places::is_typing(file, member, name) {
            let message = format!("`{name}` is redundant in a union");
            found.push_range(&file.place, typing_places::range(file, member), message);
        }
    }
}

fn check_none(file: &FileContext<'_>, found: &mut Diagnostics) {
    for place in typing_places::places(file, UNIONS) {
        let is_union = union_members::bit_or(file, place).is_some()
            || union_members::subscript_of(file, place, "Union").is_some();
        if !is_union || union_members::is_nested(file, place, "Union") {
            continue;
        }
        let members = union_members::leaves(file, place);
        if is_none_before_the_end(file, place, &members) && file.semantic.in_type_definition(place)
        {
            found.push_range(
                &file.place,
                typing_places::range(file, place),
                "`None` not at the end of the type union".to_owned(),
            );
        }
    }
}

fn is_none_before_the_end(file: &FileContext<'_>, place: Place, members: &[NodeId]) -> bool {
    let ast = typing_places::tree(file, place);
    let is_none = |node: &NodeId| {
        matches!(
            ast.kind(*node),
            NodeKind::Expr(Expr::Constant { value, .. }) if matches!(value.kind, LiteralKind::None)
        )
    };
    members.last().is_some_and(|last| !is_none(last)) && members.iter().any(is_none)
}

fn check_nested_literal(file: &FileContext<'_>, found: &mut Diagnostics) {
    for place in typing_places::places(file, &[NodeType::Subscript]) {
        let Some(slice) = union_members::subscript_of(file, place, "Literal") else {
            continue;
        };
        if union_members::is_nested(file, place, "Literal")
            || !has_nested_member(file, place, slice)
        {
            continue;
        }
        found.push_range(
            &file.place,
            typing_places::range(file, place),
            "unnecessary nested `Literal`".to_owned(),
        );
    }
}

fn has_nested_member(file: &FileContext<'_>, place: Place, slice: NodeId) -> bool {
    let members =
        |node| union_members::tuple_elements(file, place, node).unwrap_or_else(|| vec![node]);
    let mut waiting: Vec<(NodeId, bool)> = members(slice)
        .into_iter()
        .map(|member| (member, false))
        .collect();
    while let Some((node, is_inner)) = waiting.pop() {
        let at = Place { node, ..place };
        if matches!(
            typing_places::tree(file, at).kind(node),
            NodeKind::Expr(Expr::Subscript { .. })
        ) {
            if let Some(slice) = union_members::subscript_of(file, at, "Literal") {
                waiting.extend(members(slice).into_iter().map(|member| (member, true)));
            }
        } else if is_inner {
            return true;
        }
    }
    false
}
