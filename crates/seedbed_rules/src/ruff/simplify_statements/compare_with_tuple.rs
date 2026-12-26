use std::borrow::Cow;
use std::collections::BTreeMap;

use seedbed_python::{BoolOperator, CmpOperator, Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::comment_spans;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const COMPARE_WITH_TUPLE: Rule = Rule {
    name: "compare-with-tuple",
    summary: "one name compared for equality with several names",
    advice: "test membership in a tuple",
    origin: Origin::Ruff("SIM109"),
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
    let mut compared = BTreeMap::new();
    for value in site.ast.list(*values) {
        if let Some(name) = compared_name(site.ast, *value) {
            *compared.entry(name).or_insert(0_usize) += 1;
        }
    }
    compared.retain(|_, count| *count > 1);
    let range = site.range(site.node);
    if compared.is_empty() || comment_spans::has_comments(file.ast, range) {
        return;
    }
    for name in compared.keys() {
        let message = format!("test `{name}` for membership in a tuple of the values");
        found.push_range(&file.place, range, message);
    }
}

fn compared_name(ast: &Ast, node: NodeId) -> Option<Cow<'_, str>> {
    let NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    }) = ast.kind(node)
    else {
        return None;
    };
    let ([CmpOperator::Eq], [right]) = (ast.operators(*ops), ast.list(*comparators)) else {
        return None;
    };
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*left) else {
        return None;
    };
    matches!(ast.kind(*right), NodeKind::Expr(Expr::Name { .. })).then(|| ast.identifier(*id))
}
