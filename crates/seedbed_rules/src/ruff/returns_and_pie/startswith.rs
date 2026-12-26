use std::collections::BTreeMap;

use seedbed_python::{BoolOperator, Expr, NodeId, NodeKind};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Target;

use crate::diagnostic::Diagnostics;
use crate::ruff::seen_name;
use crate::ruff::trees::{self, Tree};
use crate::ruff::typed_bindings::{self, Wanted};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MULTIPLE_STARTS_ENDS_WITH: Rule = Rule {
    name: "multiple-starts-ends-with",
    summary: "startswith or endswith called several times",
    advice: "pass one tuple to one call",
    origin: Origin::Ruff("PIE810"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kind(NodeType::BoolOp) {
            let NodeKind::Expr(Expr::BoolOp { op, values }) = tree.ast.kind(node) else {
                continue;
            };
            if !matches!(op, BoolOperator::Or) {
                continue;
            }
            for method in repeated(file, tree, tree.ast.list(*values)) {
                let message = format!("call {method} once with a tuple");
                found.push_range(&file.place, tree.range(node), message);
            }
        }
    }
}

fn repeated(
    file: &FileContext<'_>,
    tree: Tree<'_>,
    values: &[NodeId],
) -> impl Iterator<Item = String> {
    let mut calls = BTreeMap::new();
    for value in values {
        if let Some(key) = affix_call(file, tree, *value) {
            *calls.entry(key).or_insert(0_usize) += 1;
        }
    }
    calls
        .into_iter()
        .filter_map(|((method, _), count)| (count > 1).then_some(method))
}

fn affix_call(file: &FileContext<'_>, tree: Tree<'_>, call: NodeId) -> Option<(String, String)> {
    let ast = tree.ast;
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(call)
    else {
        return None;
    };
    if keywords.len != 0 {
        return None;
    }
    let [argument] = ast.list(*args) else {
        return None;
    };
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(*func) else {
        return None;
    };
    let method = ast.identifier(*attr);
    if method != "startswith" && method != "endswith" {
        return None;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*value) else {
        return None;
    };
    if is_bound_to_tuple(file, tree, *argument) {
        return None;
    }
    Some((method.into_owned(), ast.identifier(*id).into_owned()))
}

fn is_bound_to_tuple(file: &FileContext<'_>, tree: Tree<'_>, argument: NodeId) -> bool {
    let NodeKind::Expr(Expr::Name { id, .. }) = tree.ast.kind(argument) else {
        return false;
    };
    let place = tree.place(argument);
    let Target::Binding(id) = seen_name::target(file, place, &tree.ast.identifier(*id)) else {
        return false;
    };
    typed_bindings::is_of(file, place, file.semantic.binding(id), Wanted::Tuple)
}
