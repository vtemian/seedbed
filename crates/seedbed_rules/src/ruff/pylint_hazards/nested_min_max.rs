use seedbed_python::NodeId;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::pylint_hazards::calls;
use crate::ruff::trees::Tree;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;
pub(super) const NESTED_MIN_MAX: Rule = Rule {
    name: "nested-min-max",
    summary: "min or max nested in the same function",
    advice: "pass all the values to one call",
    origin: Origin::Ruff("PLW3301"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (tree, node) in calls::calls(file) {
        check_call(file, (tree, node), found);
    }
}

fn check_call(file: &FileContext<'_>, (tree, node): (Tree<'_>, NodeId), found: &mut Diagnostics) {
    let Some(call) = call_arguments::call(tree.ast, node) else {
        return;
    };
    if call.args.len() < 2 || !has_inner_call(&tree, call) {
        return;
    }
    let Some(name) = extremum(file, tree, node) else {
        return;
    };
    let is_nested = call
        .args
        .iter()
        .any(|argument| extremum(file, tree, *argument) == Some(name));
    if is_nested {
        let message = format!("nested `{name}` calls can be flattened");
        found.push_range(&file.place, tree.range(node), message);
    }
}

fn has_inner_call(tree: &Tree<'_>, call: Call<'_>) -> bool {
    call.args.iter().any(|argument| {
        call_arguments::call(tree.ast, *argument).is_some_and(|inner| inner.keywords.is_empty())
    })
}

fn extremum(file: &FileContext<'_>, tree: Tree<'_>, node: NodeId) -> Option<&'static str> {
    let call = call_arguments::call(tree.ast, node)?;
    if !call.keywords.is_empty() {
        return None;
    }
    match calls::path(file, tree, node)?.as_str() {
        "builtins.min" => Some("min"),
        "builtins.max" => Some("max"),
        _ => None,
    }
}
