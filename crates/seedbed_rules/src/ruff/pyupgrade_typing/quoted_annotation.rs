use seedbed_python::{Expr, NodeKind};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::{annotation_context, typing_places};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const QUOTED_ANNOTATION: Rule = Rule {
    name: "quoted-annotation",
    summary: "quotes around an annotation that is not evaluated",
    advice: "remove the quotes",
    origin: Origin::Ruff("UP037"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (_, quoted) in file.semantic.quoted() {
        let place: Place = quoted.place;
        if !quoted.annotation.is_indented()
            && annotation_context::is_typing_only(file, place)
            && !is_forward_reference(file, place)
        {
            let message = "remove quotes from type annotation".to_owned();
            found.push_range(&file.place, typing_places::range(file, place), message);
        }
    }
}

fn is_forward_reference(file: &FileContext<'_>, place: Place) -> bool {
    let ast = typing_places::tree(file, place);
    let Some(parent) = ast.parent(place.node) else {
        return false;
    };
    let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(parent) else {
        return false;
    };
    let function = Place {
        node: *func,
        ..place
    };
    typing_places::name_of(file, function).is_some_and(|name| {
        typing_places::typing_member(&name) == Some("ForwardRef")
            || name.is("annotationlib.ForwardRef")
    })
}
