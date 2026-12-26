use std::collections::BTreeSet;

use seedbed_python::{Expr, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::{brace_format, constant_values, sites};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const FORMAT_LITERALS: Rule = Rule {
    name: "format-literals",
    summary: "explicit positional indices in a format call",
    advice: "drop the indices",
    origin: Origin::Ruff("UP030"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let ast = site.ast;
        let Some(call) = call_arguments::call(ast, site.node) else {
            continue;
        };
        let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(call.func) else {
            continue;
        };
        if ast.identifier(*attr) != "format" {
            continue;
        }
        let Some(text) = constant_values::text(ast, *value) else {
            continue;
        };
        if brace_format::summary(&text).is_ok_and(|summary| is_explicit(ast, &summary, call)) {
            let message = "use implicit references for positional format fields".to_owned();
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn is_explicit(ast: &Ast, summary: &brace_format::Summary<'_>, call: Call<'_>) -> bool {
    let indices = &summary.indices;
    if summary.nested || !summary.keywords.is_empty() || summary.automatic > 0 {
        return false;
    }
    let present: BTreeSet<usize> = indices.iter().copied().collect();
    if indices.is_empty() || !(0..indices.len()).all(|index| present.contains(&index)) {
        return false;
    }
    if indices.iter().enumerate().all(|(at, index)| at == *index) {
        return true;
    }
    call.keywords.is_empty()
        && call.args.len() >= indices.len()
        && !call
            .args
            .iter()
            .take(indices.len())
            .any(|argument| matches!(ast.kind(*argument), NodeKind::Expr(Expr::Starred { .. })))
}
