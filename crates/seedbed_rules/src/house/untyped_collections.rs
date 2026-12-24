use std::collections::HashMap;

use seedbed_project::Role;
use seedbed_python::{NodeId, NodeKind};
use seedbed_python_ast::{Ast, Constant, Field};
use seedbed_python_semantic::{Place, Quoted, QuotedId, Resolution};

use crate::diagnostic::Diagnostics;
use crate::house::annotation::{child_in, last_name, parameters};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const BARE: [&str; 4] = ["dict", "list", "Dict", "List"];
const COLLECTIONS: [&str; 4] = [
    "builtins.dict",
    "builtins.list",
    "typing.Dict",
    "typing.List",
];

pub(crate) const UNTYPED_COLLECTIONS: Rule = Rule {
    name: "untyped-collections",
    summary: "a bare dict or list as a parameter or return annotation",
    advice: "name the shape: a Record, NamedTuple, TypedDict or a parameterised dict[str, X]/list[X]",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Script, Role::Migration],
    check: Check::File(check),
};

type Quotes<'run> = HashMap<(Option<QuotedId>, u32), (QuotedId, &'run Quoted)>;

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let quotes: Quotes<'_> = file
        .semantic
        .quoted()
        .map(|(id, quoted)| ((quoted.place.quoted, quoted.place.node.0), (id, quoted)))
        .collect();
    for function in file.ast.functions() {
        check_function(file, &quotes, function, found);
    }
}

fn check_function(
    file: &FileContext<'_>,
    quotes: &Quotes<'_>,
    function: NodeId,
    found: &mut Diagnostics,
) {
    let ast = file.ast;
    let name = ast.function_name(function).unwrap_or_default();
    let subject = ast.dotted_name(function).unwrap_or_default();
    for parameter in parameters(ast, function) {
        let annotation = child_in(ast, parameter, Field::Annotation);
        let Some(bare) = annotation.and_then(|node| bare(file, quotes, node)) else {
            continue;
        };
        let NodeKind::Arg(arg) = ast.kind(parameter) else {
            continue;
        };
        let parameter = ast.identifier(arg.arg);
        let message = format!("parameter {parameter} of {name} is a bare {bare}");
        found.push_named(file, function, &subject, message);
    }
    let returns = child_in(ast, function, Field::Returns);
    if let Some(bare) = returns.and_then(|node| bare(file, quotes, node)) {
        let message = format!("{name} returns a bare {bare}");
        found.push_named(file, function, &subject, message);
    }
}

fn bare(file: &FileContext<'_>, quotes: &Quotes<'_>, annotation: NodeId) -> Option<String> {
    let mut tree: &Ast = file.ast;
    let mut place = Place::file(annotation);
    while matches!(tree.constant(place.node), Some(Constant::Text(_))) {
        let (id, found) = *quotes.get(&(place.quoted, place.node.0))?;
        tree = found.annotation.ast();
        place = Place {
            quoted: Some(id),
            node: tree.root(),
        };
    }
    let written = last_name(tree, place.node)?;
    is_collection(file, place, &written).then(|| written.into_owned())
}

fn is_collection(file: &FileContext<'_>, place: Place, written: &str) -> bool {
    let names = file.semantic.qualified_names(file.ast, place);
    if names.is_empty() {
        return BARE.contains(&written) && is_unbound(file, place);
    }
    names
        .iter()
        .any(|name| COLLECTIONS.iter().any(|path| name.is(path)))
}

fn is_unbound(file: &FileContext<'_>, place: Place) -> bool {
    let reference = file.semantic.reference_at(place);
    reference.is_some_and(|id| {
        matches!(
            file.semantic.reference(id).resolution,
            Resolution::BuiltinOrStar | Resolution::StarImport | Resolution::Unresolved
        )
    })
}
