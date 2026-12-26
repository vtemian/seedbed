use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::ruff::pyupgrade_literals::import_bindings::ImportBindings;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const BUILTINS: &[&str] = &[
    "*",
    "ascii",
    "bytes",
    "chr",
    "dict",
    "filter",
    "hex",
    "input",
    "int",
    "isinstance",
    "list",
    "map",
    "max",
    "min",
    "next",
    "object",
    "oct",
    "open",
    "pow",
    "range",
    "round",
    "str",
    "super",
    "zip",
];

pub(super) const UNNECESSARY_BUILTIN_IMPORT: Rule = Rule {
    name: "unnecessary-builtin-import",
    summary: "an import of a builtin",
    advice: "remove the import",
    origin: Origin::Ruff("UP029"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut bound = None;
    for statement in file.ast.of_kind(NodeType::ImportFrom) {
        let NodeKind::Stmt(Stmt::ImportFrom {
            module: Some(module),
            level,
            ..
        }) = file.ast.kind(statement)
        else {
            continue;
        };
        if level.unwrap_or_default() != 0 {
            continue;
        }
        let module = file.ast.identifier(*module);
        let mut names = Vec::new();
        for alias in file.ast.children(statement) {
            let NodeKind::Alias(parts) = file.ast.kind(alias) else {
                continue;
            };
            let name = file.ast.identifier(parts.name);
            if parts.asname.is_some() || !is_builtin_member(&module, &name) {
                continue;
            }
            let bound = bound.get_or_insert_with(|| ImportBindings::of(file.semantic));
            if name == "*" || !shadows(file, bound, alias) {
                names.push(name);
            }
        }
        if !names.is_empty() {
            names.sort_unstable();
            let message = format!("unnecessary builtin import: {}", names.join(", "));
            found.push(file, statement, message);
        }
    }
}

fn is_builtin_member(module: &str, name: &str) -> bool {
    match module {
        "builtins" | "six.moves.builtins" => BUILTINS.contains(&name),
        "io" => name == "open",
        "six" => matches!(name, "callable" | "next"),
        "six.moves" => matches!(name, "filter" | "input" | "map" | "range" | "zip"),
        _ => false,
    }
}

fn shadows(file: &FileContext<'_>, bound: &ImportBindings, alias: NodeId) -> bool {
    bound
        .of_alias(alias)
        .is_some_and(|id| binding_facts::linear(file).replaces_a_binding(id))
}
