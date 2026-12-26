use seedbed_python::{BoolOperator, Expr, NodeId, NodeKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::{called, comparable};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const DUPLICATE_ISINSTANCE_CALL: Rule = Rule {
    name: "duplicate-isinstance-call",
    summary: "several isinstance calls on one value joined by or",
    advice: "pass a tuple of types to one call",
    origin: Origin::Ruff("SIM101"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::BoolOp) {
        check_operation(file, site, found);
    }
}

fn check_operation(file: &FileContext<'_>, site: Site<'_>, found: &mut Diagnostics) {
    let NodeKind::Expr(Expr::BoolOp {
        op: BoolOperator::Or,
        values,
    }) = site.ast.kind(site.node)
    else {
        return;
    };
    let mut last = None;
    let mut length = 0_usize;
    for value in site.ast.list(*values) {
        let target = isinstance_target(file, site, *value);
        let repeats = last
            .zip(target)
            .is_some_and(|(last, target)| comparable::same(site.ast, last, target));
        length = if repeats { length + 1 } else { 1 };
        if length == 2 {
            let message = "pass a tuple of types to one isinstance call";
            found.push_range(&file.place, site.range(site.node), message.to_owned());
        }
        last = target;
    }
}

fn isinstance_target(file: &FileContext<'_>, site: Site<'_>, node: NodeId) -> Option<NodeId> {
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = site.ast.kind(node)
    else {
        return None;
    };
    let [target, _] = site.ast.list(*args) else {
        return None;
    };
    if keywords.len != 0 {
        return None;
    }
    let wanted = "builtins.isinstance";
    let is_wanted = if site.quoted.is_none() {
        called::is(file, node, wanted)
    } else {
        file.semantic
            .qualified_name(file.ast, site.place(*func))
            .is_some_and(|name| name.is(wanted))
    };
    is_wanted.then_some(*target)
}
