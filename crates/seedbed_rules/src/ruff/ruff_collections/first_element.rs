use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::constant_values;
use crate::ruff::sites::{self, Site};
use crate::ruff::star_builtins;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_ITERABLE_ALLOCATION_FOR_FIRST_ELEMENT: Rule = Rule {
    name: "unnecessary-iterable-allocation-for-first-element",
    summary: "a whole collection built to take its first element",
    advice: "use next(iter(...))",
    origin: Origin::Ruff("RUF015"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Subscript) {
        if let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = site.ast.kind(site.node)
            && is_zero(site, *slice)
        {
            check_taken(file, site, *value, found);
        }
    }
    for site in sites::of_kind(file, NodeType::Call) {
        if let Some(value) = popped(site) {
            check_taken(file, site, value, found);
        }
    }
}

fn is_zero(site: Site<'_>, node: NodeId) -> bool {
    constant_values::integer(site.ast, node).and_then(|value| value.small()) == Some(0)
}

fn popped(site: Site<'_>) -> Option<NodeId> {
    let call = call_arguments::call(site.ast, site.node)?;
    let [argument] = call.args else {
        return None;
    };
    if !call.keywords.is_empty() || !is_zero(site, *argument) {
        return None;
    }
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = site.ast.kind(call.func) else {
        return None;
    };
    (site.ast.identifier(*attr) == "pop").then_some(*value)
}

fn check_taken(file: &FileContext<'_>, site: Site<'_>, value: NodeId, found: &mut Diagnostics) {
    if is_built(file, site, value) {
        let message = "take the first element with next(iter(...))".to_owned();
        found.push_range(&file.place, site.range(site.node), message);
    }
}

fn is_built(file: &FileContext<'_>, site: Site<'_>, value: NodeId) -> bool {
    let ast = site.ast;
    let kind = ast.kind(value);
    if matches!(kind, NodeKind::Expr(Expr::ListComp { .. })) {
        return true;
    }
    if let NodeKind::Expr(Expr::List { elts, .. }) = kind {
        let [only] = ast.list(*elts) else {
            return false;
        };
        return matches!(ast.kind(*only), NodeKind::Expr(Expr::Starred { .. }));
    }
    let Some(call) = call_arguments::call(ast, value) else {
        return false;
    };
    call.args.len() == 1
        && star_builtins::name_at(file, site, call.func)
            .is_some_and(|name| name.is("builtins.list") || name.is("builtins.tuple"))
}
