use seedbed_python::{Expr, NodeKind};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::{literals, seen_name, target_version, typing_places};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_DEFAULT_TYPE_ARGS: Rule = Rule {
    name: "unnecessary-default-type-args",
    summary: "trailing None type arguments that are the default",
    advice: "leave them out",
    origin: Origin::Ruff("UP043"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::is_stub(file) && !target_version::targets(file, 13) {
        return;
    }
    for place in typing_places::places(file, &[NodeType::Subscript]) {
        let ast = typing_places::tree(file, place);
        let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = ast.kind(place.node) else {
            continue;
        };
        let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(*slice) else {
            continue;
        };
        let elements = ast.list(*elts);
        let trailing = elements.len() > 1
            && elements
                .last()
                .is_some_and(|last| literals::is_none(ast, *last));
        let value = Place {
            node: *value,
            ..place
        };
        if trailing && takes_defaults(file, value, elements.len()) {
            let message = "unnecessary default type arguments".to_owned();
            found.push_range(&file.place, typing_places::range(file, place), message);
        }
    }
}

fn takes_defaults(file: &FileContext<'_>, value: Place, count: usize) -> bool {
    seen_name::qualified_name(file, value).is_some_and(|name| {
        let abc = || name.path.strip_prefix("collections.abc.");
        match typing_places::typing_member(&name).or_else(abc) {
            Some("Generator") => count == 2 || count == 3,
            Some("AsyncGenerator") => count == 2,
            _ => false,
        }
    })
}
