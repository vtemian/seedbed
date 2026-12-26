use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::sites::{self, Site};
use crate::ruff::star_builtins;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const QUADRATIC_LIST_SUMMATION: Rule = Rule {
    name: "quadratic-list-summation",
    summary: "lists joined with sum()",
    advice: "use itertools.chain or a comprehension",
    origin: Origin::Ruff("RUF017"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        check_call(file, site, found);
    }
}

fn check_call(file: &FileContext<'_>, site: Site<'_>, found: &mut Diagnostics) {
    let Some(call) = call_arguments::call(site.ast, site.node) else {
        return;
    };
    let Some(start) = call.argument("start", 1) else {
        return;
    };
    if call.args.is_empty() || !is_empty_list(file, site, start) {
        return;
    }
    if star_builtins::name_at(file, site, call.func).is_some_and(|name| name.is("builtins.sum")) {
        let message = "joining lists with sum() takes quadratic time".to_owned();
        found.push_range(&file.place, site.range(site.node), message);
    }
}

fn is_empty_list(file: &FileContext<'_>, site: Site<'_>, node: NodeId) -> bool {
    if let NodeKind::Expr(Expr::List { elts, .. }) = site.ast.kind(node) {
        return site.ast.list(*elts).is_empty();
    }
    call_arguments::call(site.ast, node).is_some_and(|call| {
        call.args.is_empty()
            && call.keywords.is_empty()
            && star_builtins::name_at(file, site, call.func)
                .is_some_and(|name| name.is("builtins.list"))
    })
}
