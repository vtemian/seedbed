use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use super::shared::{self, Call};
use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::{comparable, constant_values};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_CALL_AROUND_SORTED: Rule = Rule {
    name: "unnecessary-call-around-sorted",
    summary: "list() or reversed() around sorted()",
    advice: "drop the call to list, or pass reverse=True to sorted",
    origin: Origin::Ruff("C413"),
    exempt_roles: &[],
    check: Check::File(check_around),
};

pub(super) const UNNECESSARY_DOUBLE_CAST_OR_PROCESS: Rule = Rule {
    name: "unnecessary-double-cast-or-process",
    summary: "a collection call around a call that already did its work",
    advice: "drop the inner call",
    origin: Origin::Ruff("C414"),
    exempt_roles: &[],
    check: Check::File(check_double),
};

pub(super) const UNNECESSARY_SUBSCRIPT_REVERSAL: Rule = Rule {
    name: "unnecessary-subscript-reversal",
    summary: "a [::-1] inside set, sorted or reversed",
    advice: "drop the reversal",
    origin: Origin::Ruff("C415"),
    exempt_roles: &[],
    check: Check::File(check_reversal),
};

fn check_around(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some((call, inner)) = nested(site) else {
            continue;
        };
        let Some(outer) = shared::builtin_called(file, site, call.func, &["list", "reversed"])
        else {
            continue;
        };
        if shared::builtin_called(file, site, inner.func, &["sorted"]).is_none() {
            continue;
        }
        let message = format!("unnecessary `{outer}()` call around `sorted()`");
        found.push_range(&file.place, site.range(site.node), message);
    }
}

fn nested(site: Site<'_>) -> Option<(Call<'_>, Call<'_>)> {
    let call = shared::call(site.ast, site.node)?;
    let inner = shared::call(site.ast, *call.args.first()?)?;
    Some((call, inner))
}

fn check_double(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some((call, inner)) = nested(site) else {
            continue;
        };
        let outers = &["list", "tuple", "set", "reversed", "sorted"];
        let Some(outer) = shared::builtin_called(file, site, call.func, outers) else {
            continue;
        };
        let inners = &["list", "tuple", "set", "reversed", "sorted"];
        let Some(name) = shared::builtin_called(file, site, inner.func, inners) else {
            continue;
        };
        if name == "sorted"
            && outer == "sorted"
            && !same_keywords(site.ast, inner.keywords, call.keywords)
        {
            continue;
        }
        if is_redundant(outer, name) {
            let message = format!("unnecessary `{name}()` call within `{outer}()`");
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn is_redundant(outer: &str, inner: &str) -> bool {
    matches!(
        (outer, inner),
        ("set" | "sorted", "list" | "tuple" | "reversed" | "sorted")
            | ("set", "set")
            | ("list" | "tuple", "list" | "tuple")
    )
}

fn same_keywords(ast: &Ast, inner: &[NodeId], outer: &[NodeId]) -> bool {
    inner.len() == outer.len()
        && inner.iter().all(|left| {
            outer
                .iter()
                .any(|right| comparable::same(ast, *left, *right))
        })
}

fn check_reversal(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = shared::call(site.ast, site.node) else {
            continue;
        };
        let Some(first) = call.args.first() else {
            continue;
        };
        if !is_reversal(site.ast, *first) {
            continue;
        }
        let names = &["reversed", "set", "sorted"];
        if let Some(name) = shared::builtin_called(file, site, call.func, names) {
            let message = format!("unnecessary subscript reversal of iterable within `{name}()`");
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn is_reversal(ast: &Ast, node: NodeId) -> bool {
    let NodeKind::Expr(Expr::Subscript { slice, .. }) = ast.kind(node) else {
        return false;
    };
    let NodeKind::Expr(Expr::Slice {
        lower: None,
        upper: None,
        step: Some(step),
    }) = ast.kind(*slice)
    else {
        return false;
    };
    let NodeKind::Expr(Expr::UnaryOp {
        op: seedbed_python::UnaryOperator::USub,
        operand,
    }) = ast.kind(*step)
    else {
        return false;
    };
    constant_values::integer(ast, *operand).is_some_and(|value| value.small() == Some(1))
}
