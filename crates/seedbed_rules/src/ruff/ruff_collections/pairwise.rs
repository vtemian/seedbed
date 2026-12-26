use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::constant_values;
use crate::ruff::sites::{self, Site};
use crate::ruff::star_builtins;
use crate::ruff::target_version;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ZIP_INSTEAD_OF_PAIRWISE: Rule = Rule {
    name: "zip-instead-of-pairwise",
    summary: "zip() over successive pairs",
    advice: "use itertools.pairwise()",
    origin: Origin::Ruff("RUF007"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 10) {
        return;
    }
    for site in sites::of_kind(file, NodeType::Call) {
        check_call(file, site, found);
    }
}

fn check_call(file: &FileContext<'_>, site: Site<'_>, found: &mut Diagnostics) {
    let ast = site.ast;
    let Some(call) = call_arguments::call(ast, site.node) else {
        return;
    };
    let [first, second] = call.args else {
        return;
    };
    let Some((second_name, second_start)) = slice_of(ast, *second) else {
        return;
    };
    let whole = name_of(ast, *first).map(|name| (name, 0));
    let Some((first_name, first_start)) = whole.or_else(|| slice_of(ast, *first)) else {
        return;
    };
    if first_name != second_name || second_start - first_start != 1 {
        return;
    }
    if star_builtins::name_at(file, site, call.func).is_some_and(|name| name.is("builtins.zip")) {
        let message = "use itertools.pairwise() to iterate over successive pairs".to_owned();
        found.push_range(&file.place, site.range(call.func), message);
    }
}

fn name_of(ast: &Ast, node: NodeId) -> Option<String> {
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) else {
        return None;
    };
    Some(ast.identifier(*id).into_owned())
}

fn slice_of(ast: &Ast, node: NodeId) -> Option<(String, i64)> {
    let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = ast.kind(node) else {
        return None;
    };
    let name = name_of(ast, *value)?;
    let NodeKind::Expr(Expr::Slice { lower, step, .. }) = ast.kind(*slice) else {
        return None;
    };
    if step.is_some_and(|step| small(ast, step) != Some(1)) {
        return None;
    }
    let start = match lower {
        Some(lower) => small(ast, *lower)?,
        None => 0,
    };
    Some((name, start))
}

fn small(ast: &Ast, node: NodeId) -> Option<i64> {
    let value = constant_values::integer(ast, node)?.small()?;
    i32::try_from(value).ok().map(i64::from)
}
