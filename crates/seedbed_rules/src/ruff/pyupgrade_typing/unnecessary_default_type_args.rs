use seedbed_python::{Expr, NodeKind};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::{literals, target_version, typing_places};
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
    let names = file.semantic.qualified_names(file.ast, value);
    !names.is_empty()
        && names.iter().all(|name| {
            let member = typing_places::typing_member(name).or_else(|| {
                let abc = name.path.strip_prefix("collections.abc.");
                abc.filter(|_| name.is(&name.path))
            });
            match member {
                Some("Generator") => count == 2 || count == 3,
                Some("AsyncGenerator") => count == 2,
                _ => false,
            }
        })
}
