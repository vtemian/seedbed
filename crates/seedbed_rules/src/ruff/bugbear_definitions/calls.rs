use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::sites::{self, Site};
use crate::ruff::{immutability, seen_module, star_builtins};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const USELESS_CONTEXTLIB_SUPPRESS: Rule = Rule {
    name: "useless-contextlib-suppress",
    summary: "contextlib.suppress() with no exceptions",
    advice: "name the exceptions to suppress or remove the context manager",
    origin: Origin::Ruff("B022"),
    exempt_roles: &[],
    check: Check::File(check_suppress),
};

pub(super) const STAR_ARG_UNPACKING_AFTER_KEYWORD_ARG: Rule = Rule {
    name: "star-arg-unpacking-after-keyword-arg",
    summary: "star-arg unpacking after a keyword argument",
    advice: "put the unpacking before the keyword arguments",
    origin: Origin::Ruff("B026"),
    exempt_roles: &[],
    check: Check::File(check_star_after_keyword),
};

pub(super) const NO_EXPLICIT_STACKLEVEL: Rule = Rule {
    name: "no-explicit-stacklevel",
    summary: "warnings.warn without an explicit stacklevel",
    advice: "set stacklevel, usually stacklevel=2",
    origin: Origin::Ruff("B028"),
    exempt_roles: &[],
    check: Check::File(check_stacklevel),
};

pub(super) const RE_SUB_POSITIONAL_ARGS: Rule = Rule {
    name: "re-sub-positional-args",
    summary: "re.sub, re.subn or re.split with count, maxsplit or flags by position",
    advice: "pass count, maxsplit and flags by keyword",
    origin: Origin::Ruff("B034"),
    exempt_roles: &[],
    check: Check::File(check_re_sub),
};

pub(super) const MUTABLE_CONTEXTVAR_DEFAULT: Rule = Rule {
    name: "mutable-contextvar-default",
    summary: "a mutable default for ContextVar",
    advice: "default to None and set the value in the context",
    origin: Origin::Ruff("B039"),
    exempt_roles: &[],
    check: Check::File(check_contextvar),
};

fn calls<'file>(file: &FileContext<'file>) -> impl Iterator<Item = (Site<'file>, Call<'file>)> {
    sites::of_kind(file, NodeType::Call).filter_map(|site| {
        let call = call_arguments::call(site.ast, site.node)?;
        Some((site, call))
    })
}

fn check_suppress(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, call) in calls(file) {
        if call.args.is_empty() && site.calls(file, "contextlib.suppress") {
            let message = "no exceptions are passed to `contextlib.suppress`";
            found.push_range(&file.place, site.range(site.node), message.to_owned());
        }
    }
}

fn check_star_after_keyword(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, call) in calls(file) {
        let Some(keyword) = call.keywords.first() else {
            continue;
        };
        let first = site.ast.range(*keyword).start;
        let late = call
            .args
            .iter()
            .filter(|arg| is_starred(site, **arg) && site.ast.range(**arg).start > first);
        for arg in late {
            let message = "star-arg unpacking after a keyword argument";
            found.push_range(&file.place, site.range(*arg), message.to_owned());
        }
    }
}

fn is_starred(site: Site<'_>, node: NodeId) -> bool {
    matches!(site.ast.kind(node), NodeKind::Expr(Expr::Starred { .. }))
}

fn check_stacklevel(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, call) in calls(file) {
        if !site.calls(file, "warnings.warn") || sets_stacklevel(site, call) {
            continue;
        }
        let message = "no explicit `stacklevel` keyword argument";
        found.push_range(&file.place, site.range(call.func), message.to_owned());
    }
}

fn sets_stacklevel(site: Site<'_>, call: Call<'_>) -> bool {
    let has_prefixes = call
        .keyword("skip_file_prefixes")
        .is_some_and(|(_, value)| {
            !matches!(
                site.ast.kind(value),
                NodeKind::Expr(Expr::Tuple { elts, .. }) if site.ast.list(*elts).is_empty()
            )
        });
    let unpacks = call.args.iter().any(|arg| is_starred(site, *arg))
        || call.keywords.iter().any(|keyword| {
            call_arguments::keyword_parts(site.ast, *keyword).is_some_and(|(arg, _)| arg.is_none())
        });
    call.argument("stacklevel", 2).is_some() || has_prefixes || unpacks
}

fn check_re_sub(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, call) in calls(file) {
        if call.args.len() <= 2 {
            continue;
        }
        let Some(name) = site.callee(file) else {
            continue;
        };
        let (method, parameter, allowed) = if name.is("re.sub") {
            ("re.sub", "count", 3)
        } else if name.is("re.subn") {
            ("re.subn", "count", 3)
        } else if name.is("re.split") {
            ("re.split", "maxsplit", 2)
        } else {
            continue;
        };
        if call.args.len() > allowed && seen_module::is_seen(file, site, "re") {
            let message = format!("`{method}` should pass `{parameter}` and `flags` as keywords");
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn check_contextvar(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, call) in calls(file) {
        let Some((_, default)) = call.keyword("default") else {
            continue;
        };
        if !is_mutable_default(file, site, default) || !is_context_var(file, site, call.func) {
            continue;
        }
        if seen_module::is_seen(file, site, "contextvars") {
            let message = "do not use mutable data structures for `ContextVar` defaults";
            found.push_range(&file.place, site.range(default), message.to_owned());
        }
    }
}

fn is_context_var(file: &FileContext<'_>, site: Site<'_>, func: NodeId) -> bool {
    site.name(file, unsubscripted(site, func))
        .is_some_and(|name| name.is("contextvars.ContextVar"))
}

fn unsubscripted(site: Site<'_>, node: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Subscript { value, .. }) = site.ast.kind(node) {
        return *value;
    }
    node
}

fn is_mutable_default(file: &FileContext<'_>, site: Site<'_>, default: NodeId) -> bool {
    let ast = site.ast;
    if matches!(
        ast.kind(default),
        NodeKind::Expr(
            Expr::List { .. }
                | Expr::Dict { .. }
                | Expr::Set { .. }
                | Expr::ListComp { .. }
                | Expr::DictComp { .. }
                | Expr::SetComp { .. }
        )
    ) {
        return true;
    }
    let Some(call) = call_arguments::call(ast, default) else {
        return false;
    };
    let func = unsubscripted(site, call.func);
    let is_mutable = site
        .name(file, func)
        .is_some_and(|name| immutability::is_mutable_call(&name.path));
    is_mutable || !is_immutable_call(file, site, func)
}

fn is_immutable_call(file: &FileContext<'_>, site: Site<'_>, func: NodeId) -> bool {
    if let Some(name) = site.name(file, func) {
        let is_dotted_builtin = name.path.starts_with("builtins.")
            && !matches!(site.ast.kind(func), NodeKind::Expr(Expr::Name { .. }));
        return !is_dotted_builtin
            && name.root == seedbed_python_semantic::Root::Absolute
            && immutability::is_immutable_call(&name.path);
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = site.ast.kind(func) else {
        return false;
    };
    let written = site.ast.identifier(*id);
    immutability::is_immutable_call(&format!("builtins.{written}"))
        && star_builtins::is_builtin(file, site, func, &written)
}
