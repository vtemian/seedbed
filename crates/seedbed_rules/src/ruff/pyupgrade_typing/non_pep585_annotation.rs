use std::borrow::Cow;

use seedbed_python::{Expr, ExprContext, NodeKind};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::{annotation_context, seen_name, target_version, typing_places};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const ALIASES: [(&str, &str); 8] = [
    ("Dict", "dict"),
    ("FrozenSet", "frozenset"),
    ("List", "list"),
    ("Set", "set"),
    ("Tuple", "tuple"),
    ("Type", "type"),
    ("Deque", "collections.deque"),
    ("DefaultDict", "collections.defaultdict"),
];
const MEMBERS: [&str; 8] = [
    "Dict",
    "FrozenSet",
    "List",
    "Set",
    "Tuple",
    "Type",
    "Deque",
    "DefaultDict",
];
const EXTENSIONS: [&str; 3] = ["Type", "Deque", "DefaultDict"];

pub(super) const NON_PEP585_ANNOTATION: Rule = Rule {
    name: "non-pep585-annotation",
    summary: "a typing alias of a builtin generic",
    advice: "use the builtin or collections class",
    origin: Origin::Ruff("UP006"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy)]
enum Reach {
    Everywhere,
    Annotations,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let Some(reach) = reach(file) else {
        return;
    };
    let aliases = typing_places::imported_as(file, &MEMBERS);
    for place in typing_places::places(file, &[NodeType::Name, NodeType::Attribute]) {
        let ast = typing_places::tree(file, place);
        if is_candidate(ast, place, &aliases) {
            check_reference(file, (place, reach), found);
        }
    }
}

fn is_candidate(ast: &Ast, place: Place, aliases: &[Cow<'_, str>]) -> bool {
    if let NodeKind::Expr(Expr::Attribute { attr, .. }) = ast.kind(place.node) {
        return MEMBERS.contains(&&*ast.identifier(*attr));
    }
    matches!(
        ast.kind(place.node),
        NodeKind::Expr(Expr::Name { id, ctx: ExprContext::Load }) if aliases.contains(&ast.identifier(*id))
    )
}

fn reach(file: &FileContext<'_>) -> Option<Reach> {
    if target_version::is_stub(file) || target_version::targets(file, 9) {
        return Some(Reach::Everywhere);
    }
    let later =
        target_version::targets(file, 7) && target_version::has_future_annotations(file.ast);
    later.then_some(Reach::Annotations)
}

fn check_reference(
    file: &FileContext<'_>,
    (place, reach): (Place, Reach),
    found: &mut Diagnostics,
) {
    let Some(name) = seen_name::qualified_name(file, place) else {
        return;
    };
    let Some((module, member)) = name.path.split_once('.') else {
        return;
    };
    let is_alias = match module {
        "typing" => true,
        "typing_extensions" => EXTENSIONS.contains(&member),
        _ => false,
    };
    let replacement = ALIASES.iter().find(|(alias, _)| *alias == member);
    let Some((_, replacement)) = replacement.filter(|_| is_alias && name.is(&name.path)) else {
        return;
    };
    if matches!(reach, Reach::Annotations) {
        let node = annotation_context::written_at(file, place);
        if annotation_context::annotation_of(file, node).is_none() {
            return;
        }
    }
    let written = written(typing_places::tree(file, place), place);
    let message = format!("use `{replacement}` instead of `{written}` for type annotation");
    found.push_range(&file.place, typing_places::range(file, place), message);
}

fn written(ast: &Ast, place: Place) -> String {
    let mut node = place.node;
    let mut parts = Vec::new();
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(node) {
        parts.push(ast.identifier(*attr));
        node = *value;
    }
    if let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) {
        parts.push(ast.identifier(*id));
    }
    parts.reverse();
    parts.join(".")
}
