use std::borrow::Cow;

use seedbed_python::{Expr, ExprContext, NodeKind};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::typing_places;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const TYPING_TEXT_STR_ALIAS: Rule = Rule {
    name: "typing-text-str-alias",
    summary: "typing.Text used for str",
    advice: "use str",
    origin: Origin::Ruff("UP019"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let aliases = typing_places::imported_as(file, &["Text"]);
    for place in typing_places::places(file, &[NodeType::Name, NodeType::Attribute]) {
        let ast = typing_places::tree(file, place);
        if is_candidate(ast, place, &aliases) {
            check_reference(file, place, found);
        }
    }
}

fn is_candidate(ast: &Ast, place: Place, aliases: &[Cow<'_, str>]) -> bool {
    if let NodeKind::Expr(Expr::Attribute { attr, .. }) = ast.kind(place.node) {
        return ast.identifier(*attr) == "Text";
    }
    matches!(
        ast.kind(place.node),
        NodeKind::Expr(Expr::Name { id, ctx: ExprContext::Load }) if aliases.contains(&ast.identifier(*id))
    )
}

fn check_reference(file: &FileContext<'_>, place: Place, found: &mut Diagnostics) {
    let Some(name) = typing_places::name_of(file, place) else {
        return;
    };
    let module = if name.is("typing.Text") {
        "typing"
    } else if name.is("typing_extensions.Text") {
        "typing_extensions"
    } else {
        return;
    };
    let message = format!("`{module}.Text` is deprecated, use `str`");
    found.push_range(&file.place, typing_places::range(file, place), message);
}
