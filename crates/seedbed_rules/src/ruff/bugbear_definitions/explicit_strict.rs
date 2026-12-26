use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::sites::{self, Site};
use crate::ruff::{infinite_iterables, star_builtins, target_version};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ZIP_WITHOUT_EXPLICIT_STRICT: Rule = Rule {
    name: "zip-without-explicit-strict",
    summary: "zip() without an explicit strict= parameter",
    advice: "say strict=True or strict=False",
    origin: Origin::Ruff("B905"),
    exempt_roles: &[],
    check: Check::File(check_zip),
};

pub(super) const MAP_WITHOUT_EXPLICIT_STRICT: Rule = Rule {
    name: "map-without-explicit-strict",
    summary: "map() over several iterables without an explicit strict= parameter",
    advice: "say strict=True or strict=False",
    origin: Origin::Ruff("B912"),
    exempt_roles: &[],
    check: Check::File(check_map),
};

pub(super) const BATCHED_WITHOUT_EXPLICIT_STRICT: Rule = Rule {
    name: "batched-without-explicit-strict",
    summary: "itertools.batched() without an explicit strict parameter",
    advice: "say strict=True or strict=False",
    origin: Origin::Ruff("B911"),
    exempt_roles: &[],
    check: Check::File(check_batched),
};

fn check_zip(file: &FileContext<'_>, found: &mut Diagnostics) {
    if file.config.target.is_some() && !target_version::targets(file, 10) {
        return;
    }
    for site in sites::of_kind(file, NodeType::Call) {
        check_builtin(file, site, ("zip", 2, 0), found);
    }
}

fn check_map(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 14) {
        return;
    }
    for site in sites::of_kind(file, NodeType::Call) {
        check_builtin(file, site, ("map", 3, 1), found);
    }
}

fn check_builtin(
    file: &FileContext<'_>,
    site: Site<'_>,
    (name, at_least, functions): (&str, usize, usize),
    found: &mut Diagnostics,
) {
    let Some(call) = call_arguments::call(site.ast, site.node) else {
        return;
    };
    if call.args.len() < at_least && !has_starred(site, call) {
        return;
    }
    if call.keyword("strict").is_some() || !is_builtin(file, site, call.func, name) {
        return;
    }
    if any_infinite(file, site, call.args.iter().skip(functions)) {
        return;
    }
    let message = format!("`{name}()` without an explicit `strict=` parameter");
    found.push_range(&file.place, site.range(site.node), message);
}

fn has_starred(site: Site<'_>, call: Call<'_>) -> bool {
    call.args
        .iter()
        .any(|arg| matches!(site.ast.kind(*arg), NodeKind::Expr(Expr::Starred { .. })))
}

fn is_builtin(file: &FileContext<'_>, site: Site<'_>, func: NodeId, name: &str) -> bool {
    let resolved = site.callee(file).is_some_and(|found| {
        found.root == seedbed_python_semantic::Root::Absolute
            && found.path.strip_prefix("builtins.") == Some(name)
    });
    resolved || star_builtins::is_builtin(file, site, func, name)
}

fn any_infinite<'call>(
    file: &FileContext<'_>,
    site: Site<'_>,
    mut args: impl Iterator<Item = &'call NodeId>,
) -> bool {
    args.any(|arg| infinite_iterables::is_infinite(file, site, *arg))
}

fn check_batched(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 13) {
        return;
    }
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        if call.keyword("strict").is_some() {
            continue;
        }
        let Some(iterable) = call.positional(0) else {
            continue;
        };
        if !site.calls(file, "itertools.batched")
            || infinite_iterables::is_infinite(file, site, iterable)
        {
            continue;
        }
        let message = "`itertools.batched()` without an explicit `strict` parameter";
        found.push_range(&file.place, site.range(site.node), message.to_owned());
    }
}
