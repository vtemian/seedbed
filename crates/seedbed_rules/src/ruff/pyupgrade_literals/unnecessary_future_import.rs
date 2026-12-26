use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::ruff::pyupgrade_literals::import_bindings::ImportBindings;
use crate::ruff::target_version;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const REMOVABLE: &[&str] = &[
    "nested_scopes",
    "generators",
    "with_statement",
    "division",
    "absolute_import",
    "print_function",
    "unicode_literals",
    "generator_stop",
];

pub(super) const UNNECESSARY_FUTURE_IMPORT: Rule = Rule {
    name: "unnecessary-future-import",
    summary: "a __future__ import that the minimum Python version does not need",
    advice: "remove the import",
    origin: Origin::Ruff("UP010"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 7) {
        return;
    }
    let mut bound = None;
    for statement in file.ast.of_kind(NodeType::ImportFrom) {
        if !is_future(file, statement) {
            continue;
        }
        let mut names = Vec::new();
        for alias in file.ast.children(statement) {
            let NodeKind::Alias(parts) = file.ast.kind(alias) else {
                continue;
            };
            let name = file.ast.identifier(parts.name);
            if parts.asname.is_none()
                && REMOVABLE.contains(&name.as_ref())
                && !is_used(
                    file,
                    bound.get_or_insert_with(|| ImportBindings::of(file.semantic)),
                    alias,
                )
            {
                names.push(name);
            }
        }
        if !names.is_empty() {
            names.sort_unstable();
            let names = names.join(", ");
            let message = format!("unnecessary __future__ import for this Python: {names}");
            found.push(file, statement, message);
        }
    }
}

fn is_future(file: &FileContext<'_>, statement: NodeId) -> bool {
    matches!(
        file.ast.kind(statement),
        NodeKind::Stmt(Stmt::ImportFrom { module: Some(module), level, .. })
            if level.unwrap_or_default() == 0 && file.ast.identifier(*module) == "__future__"
    )
}

fn is_used(file: &FileContext<'_>, bound: &ImportBindings, alias: NodeId) -> bool {
    bound
        .of_alias(alias)
        .is_some_and(|id| binding_facts::linear(file).is_used(id))
}
