use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::{call_arguments, constant_values};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const REPEATED_KEYWORD_ARGUMENT: Rule = Rule {
    name: "repeated-keyword-argument",
    summary: "a keyword argument passed twice",
    advice: "pass each keyword once",
    origin: Origin::Ruff("PLE1132"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        if call
            .keywords
            .iter()
            .any(|node| is_unpacked_dict(site, *node))
        {
            check_call(file, site, call.keywords, found);
        }
    }
}

fn is_unpacked_dict(site: Site<'_>, keyword: NodeId) -> bool {
    matches!(
        call_arguments::keyword_parts(site.ast, keyword),
        Some((None, value)) if matches!(site.ast.kind(value), NodeKind::Expr(Expr::Dict { .. }))
    )
}

fn check_call(
    file: &FileContext<'_>,
    site: Site<'_>,
    keywords: &[NodeId],
    found: &mut Diagnostics,
) {
    let parts = || {
        keywords
            .iter()
            .filter_map(|node| call_arguments::keyword_parts(site.ast, *node))
    };
    let mut seen: HashSet<String> = parts()
        .filter_map(|(arg, _)| arg)
        .map(|arg| site.ast.identifier(arg).into_owned())
        .collect();
    for (_, value) in parts().filter(|(arg, _)| arg.is_none()) {
        let NodeKind::Expr(Expr::Dict { keys, .. }) = site.ast.kind(value) else {
            continue;
        };
        for key in site.ast.optional_list(*keys).iter().flatten() {
            let Some(name) = constant_values::text(site.ast, *key) else {
                continue;
            };
            if !seen.insert(name.clone().into_owned()) {
                let message = format!("repeated keyword argument: `{name}`");
                found.push_range(&file.place, site.range(*key), message);
            }
        }
    }
}
