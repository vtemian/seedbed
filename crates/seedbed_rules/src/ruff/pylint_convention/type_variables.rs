use std::borrow::Cow;

use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Root;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::sites::{self, Site};
use crate::ruff::{constant_values, seen_module};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const TYPE_BIVARIANCE: Rule = Rule {
    name: "type-bivariance",
    summary: "a type parameter both covariant and contravariant",
    advice: "choose one variance",
    origin: Origin::Ruff("PLC0131"),
    exempt_roles: &[],
    check: Check::File(check_bivariance),
};

pub(super) const TYPE_NAME_INCORRECT_VARIANCE: Rule = Rule {
    name: "type-name-incorrect-variance",
    summary: "a type parameter name that does not say its variance",
    advice: "end the name with _co or _contra to match the variance",
    origin: Origin::Ruff("PLC0105"),
    exempt_roles: &[],
    check: Check::File(check_variance_name),
};

pub(super) const TYPE_PARAM_NAME_MISMATCH: Rule = Rule {
    name: "type-param-name-mismatch",
    summary: "a type parameter named unlike its variable",
    advice: "use the variable name",
    origin: Origin::Ruff("PLC0132"),
    exempt_roles: &[],
    check: Check::File(check_name_mismatch),
};

const MODULES: [&str; 3] = ["typing", "typing_extensions", "_typeshed"];

#[derive(Clone, Copy)]
struct Assigned<'file> {
    site: Site<'file>,
    targets: &'file [NodeId],
    value: NodeId,
    call: Call<'file>,
}

fn assigned<'file>(file: &FileContext<'file>) -> impl Iterator<Item = Assigned<'file>> {
    sites::of_kind(file, NodeType::Assign).filter_map(|site| {
        let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = site.ast.kind(site.node) else {
            return None;
        };
        Some(Assigned {
            site,
            targets: site.ast.list(*targets),
            value: *value,
            call: call_arguments::call(site.ast, *value)?,
        })
    })
}

fn check_bivariance(file: &FileContext<'_>, found: &mut Diagnostics) {
    for assigned in assigned(file) {
        let ast = assigned.site.ast;
        let is_set = |name| {
            assigned
                .call
                .keyword(name)
                .is_some_and(|(_, value)| constant_values::is_true(ast, value))
        };
        if !is_set("covariant") || !is_set("contravariant") {
            continue;
        }
        let Some(kind) = constructor(file, assigned, &["TypeVar", "ParamSpec"]) else {
            continue;
        };
        let name = parameter_name(assigned)
            .map(|name| format!(" \"{name}\""))
            .unwrap_or_default();
        let message = format!("{kind}{name} cannot be both covariant and contravariant");
        found.push_range(
            &file.place,
            assigned.site.range(assigned.call.func),
            message,
        );
    }
}

fn check_variance_name(file: &FileContext<'_>, found: &mut Diagnostics) {
    for assigned in assigned(file) {
        let Some(name) = parameter_name(assigned) else {
            continue;
        };
        let ast = assigned.site.ast;
        let flag = |keyword| {
            assigned
                .call
                .keyword(keyword)
                .map(|(_, value)| constant_values::is_true(ast, value))
        };
        let (covariant, contravariant) = (flag("covariant"), flag("contravariant"));
        let is_covariant = covariant == Some(true);
        let is_contravariant = contravariant == Some(true);
        let is_wrong = if name.ends_with("_co") {
            !is_covariant
        } else if name.ends_with("_contra") {
            !is_contravariant
        } else {
            is_covariant || is_contravariant
        };
        if !is_wrong || (is_covariant && is_contravariant) {
            continue;
        }
        let Some(kind) = constructor(file, assigned, &["TypeVar", "ParamSpec"]) else {
            continue;
        };
        let suffix = if is_covariant {
            "_co"
        } else if is_contravariant {
            "_contra"
        } else {
            ""
        };
        let root = name.trim_end_matches("_co").trim_end_matches("_contra");
        let message = format!(
            "{kind} name \"{name}\" does not reflect its variance; consider \"{root}{suffix}\""
        );
        found.push_range(
            &file.place,
            assigned.site.range(assigned.call.func),
            message,
        );
    }
}

fn check_name_mismatch(file: &FileContext<'_>, found: &mut Diagnostics) {
    for assigned in assigned(file) {
        let ast = assigned.site.ast;
        let [target] = assigned.targets else {
            continue;
        };
        let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*target) else {
            continue;
        };
        let variable = ast.identifier(*id);
        let Some(name) = parameter_name(assigned) else {
            continue;
        };
        if variable == name {
            continue;
        }
        let kinds = ["TypeVar", "ParamSpec", "TypeVarTuple", "NewType"];
        let Some(kind) = constructor(file, assigned, &kinds) else {
            continue;
        };
        let message =
            format!("{kind} name {name} does not match assigned variable name {variable}");
        found.push_range(&file.place, assigned.site.range(assigned.value), message);
    }
}

fn parameter_name(assigned: Assigned<'_>) -> Option<Cow<'_, str>> {
    let ast = assigned.site.ast;
    let value = assigned.call.argument("name", 0)?;
    let NodeKind::Expr(Expr::Constant { value: literal, .. }) = ast.kind(value) else {
        return None;
    };
    if !matches!(literal.kind, LiteralKind::Str) {
        return None;
    }
    constant_values::text(ast, value)
}

fn constructor(
    file: &FileContext<'_>,
    assigned: Assigned<'_>,
    kinds: &[&'static str],
) -> Option<&'static str> {
    let site = assigned.site;
    let func = assigned.call.func;
    let name = site.name(file, func).or_else(|| {
        file.semantic
            .qualified_names(file.ast, site.place(func))
            .pop()
    })?;
    let (module, member) = name.path.rsplit_once('.')?;
    if !matches!(name.root, Root::Absolute) || !MODULES.contains(&module) {
        return None;
    }
    let kind = kinds.iter().copied().find(|kind| *kind == member)?;
    MODULES
        .iter()
        .any(|module| seen_module::is_seen(file, site, module))
        .then_some(kind)
}
