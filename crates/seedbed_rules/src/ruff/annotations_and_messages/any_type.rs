use seedbed_project::Role;

use std::collections::HashMap;

use seedbed_python::{Expr, NodeId, NodeKind, Operator};
use seedbed_python_ast::Constant;
use seedbed_python_semantic::{Place, QuotedId, Root};

use crate::diagnostic::Diagnostics;
use crate::ruff::annotations_and_messages::signatures::{self, Signature};
use crate::ruff::typing_places;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ANY_TYPE: Rule = Rule {
    name: "any-type",
    summary: "a parameter or return annotated with Any",
    advice: "annotate with the precise type",
    origin: Origin::Ruff("ANN401"),
    exempt_roles: &[Role::Test],
    check: Check::File(check_any_type),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Level {
    Top,
    Nested,
}

type Quotes = HashMap<(Option<QuotedId>, u32), QuotedId>;

fn check_any_type(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !signatures::has_annotation(file) {
        return;
    }
    let signatures = signatures::checked(file);
    let quotes = quotes(file);
    for signature in &signatures {
        if signature.is_override(file) {
            continue;
        }
        for (annotation, name) in annotations(file, signature) {
            if resolves_to_any(file, &quotes, annotation) {
                found.push(file, annotation, format!("{name} is annotated with Any"));
            }
        }
    }
}

fn annotations(file: &FileContext<'_>, signature: &Signature<'_>) -> Vec<(NodeId, String)> {
    let arguments = signature.arguments;
    let named = signature.named_parameters(file).map(|one| (one, ""));
    let starred = arguments.vararg.map(|one| (one, "*"));
    let double = arguments.kwarg.map(|one| (one, "**"));
    let mut found: Vec<(NodeId, String)> = named
        .chain(starred)
        .chain(double)
        .filter_map(|(parameter, stars)| {
            let NodeKind::Arg(arg) = file.ast.kind(parameter) else {
                return None;
            };
            let name = format!("{stars}{}", file.ast.identifier(arg.arg));
            Some((arg.annotation?, name))
        })
        .collect();
    let name = &*file.ast.identifier(signature.name);
    found.extend(signature.returns.map(|returns| (returns, name.to_owned())));
    found
}

fn key(place: Place) -> (Option<QuotedId>, u32) {
    (place.quoted, place.node.0)
}

fn quotes(file: &FileContext<'_>) -> Quotes {
    let quoted = file.semantic.quoted();
    quoted.map(|(id, one)| (key(one.place), id)).collect()
}

fn resolves_to_any(file: &FileContext<'_>, quotes: &Quotes, annotation: NodeId) -> bool {
    let mut place = Place::file(annotation);
    if is_string(file, place) {
        let Some(parsed) = parsed(file, quotes, place) else {
            return false;
        };
        place = parsed;
    }
    let mut waiting = vec![(place, Level::Top)];
    while let Some((place, level)) = waiting.pop() {
        if is_any(file, quotes, (place, level), &mut waiting) {
            return true;
        }
    }
    false
}

fn is_string(file: &FileContext<'_>, place: Place) -> bool {
    let ast = typing_places::tree(file, place);
    matches!(ast.constant(place.node), Some(Constant::Text(_)))
}

fn is_rewritten(file: &FileContext<'_>, place: Place) -> bool {
    place.quoted.is_some_and(|quoted| {
        let annotation = &file.semantic.quoted_annotation(quoted).annotation;
        annotation.rewritten().is_some()
    })
}

fn parsed(file: &FileContext<'_>, quotes: &Quotes, place: Place) -> Option<Place> {
    let id = *quotes.get(&key(place))?;
    let root = file.semantic.quoted_annotation(id).annotation.ast().root();
    Some(Place {
        quoted: Some(id),
        node: root,
    })
}

fn is_any(
    file: &FileContext<'_>,
    quotes: &Quotes,
    (place, level): (Place, Level),
    waiting: &mut Vec<(Place, Level)>,
) -> bool {
    let ast = typing_places::tree(file, place);
    let at = |node| Place { node, ..place };
    let NodeKind::Expr(expression) = ast.kind(place.node) else {
        return false;
    };
    if let Expr::Subscript { value, slice, .. } = expression {
        subscripted(file, (at(*value), at(*slice)), level, waiting);
        return false;
    }
    if let Expr::BinOp {
        left,
        op: Operator::BitOr,
        right,
    } = expression
    {
        waiting.extend([(at(*left), Level::Nested), (at(*right), Level::Nested)]);
        return false;
    }
    if matches!(expression, Expr::Constant { .. }) && is_string(file, place) {
        let found = parsed(file, quotes, place)
            .filter(|found| !is_rewritten(file, place) && !is_string(file, *found));
        waiting.extend(found.map(|found| (found, Level::Nested)));
        return found.is_none();
    }
    if !matches!(expression, Expr::Name { .. } | Expr::Attribute { .. }) {
        return false;
    }
    let member = member(file, place);
    member.as_deref() == Some("Any")
        || (level == Level::Top && member.as_deref() == Some("Optional"))
}

fn member(file: &FileContext<'_>, place: Place) -> Option<String> {
    let name = file.semantic.qualified_names(file.ast, place).pop()?;
    if name.root == Root::Local {
        let is_typing = file.module.is_some_and(|module| {
            matches!(
                module.name.as_str(),
                "typing" | "typing_extensions" | "_typeshed"
            )
        });
        return is_typing.then_some(name.path);
    }
    typing_places::typing_member(&name).map(str::to_owned)
}

fn subscripted(
    file: &FileContext<'_>,
    (value, slice): (Place, Place),
    level: Level,
    waiting: &mut Vec<(Place, Level)>,
) {
    let ast = typing_places::tree(file, slice);
    let elements = if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(slice.node) {
        ast.list(*elts)
    } else {
        std::slice::from_ref(&slice.node)
    };
    let at = |node: &NodeId| Place {
        node: *node,
        ..slice
    };
    match member(file, value).as_deref() {
        Some("Optional") => waiting.push((slice, Level::Nested)),
        Some("Union") => {
            waiting.extend(elements.iter().map(|one| (at(one), Level::Nested)));
        }
        Some("Annotated") => waiting.extend(elements.first().map(|one| (at(one), level))),
        _ => {}
    }
}
