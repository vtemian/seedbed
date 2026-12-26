use seedbed_python::{Expr, NodeId, NodeKind, TextRange};
use seedbed_python_semantic::Symbol;

use super::loops;
use super::targets;
use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::sites::Site;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const INCORRECT_DICT_ITERATOR: Rule = Rule {
    name: "incorrect-dict-iterator",
    summary: "items() is used when only the keys or the values are read",
    advice: "use keys() or values()",
    origin: Origin::Ruff("PERF102"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy)]
struct Iteration<'file> {
    site: Site<'file>,
    target: NodeId,
    iter: NodeId,
    skipped: TextRange,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, parts) in loops::loops(file) {
        let skipped = site.ast.range(parts.iter);
        let iteration = Iteration {
            site,
            target: parts.target,
            iter: parts.iter,
            skipped,
        };
        check_iteration(file, iteration, found);
    }
}

fn inherited_from(file: &FileContext<'_>, symbol: &Symbol, start: usize) -> usize {
    let semantic = file.semantic;
    let earlier = || {
        symbol
            .bindings
            .iter()
            .map(|id| semantic.binding(*id))
            .filter(move |other| other.range.start <= start)
    };
    let broken = earlier()
        .filter(|other| other.kind.unbinds())
        .map(|other| other.range.start)
        .max()
        .unwrap_or_default();
    earlier()
        .filter(|other| !other.kind.unbinds() && other.range.start >= broken)
        .map(|other| other.range.start)
        .min()
        .unwrap_or(start)
}

fn check_iteration(file: &FileContext<'_>, iteration: Iteration<'_>, found: &mut Diagnostics) {
    let ast = iteration.site.ast;
    let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(iteration.target) else {
        return;
    };
    let [key, value] = ast.list(*elts) else {
        return;
    };
    let Some(call) = call_arguments::call(ast, iteration.iter) else {
        return;
    };
    let NodeKind::Expr(Expr::Attribute { attr, .. }) = ast.kind(call.func) else {
        return;
    };
    if !call.args.is_empty() || ast.identifier(*attr) != "items" {
        return;
    }
    let is_key_unused = is_unused(file, iteration, *key);
    let is_value_unused = is_unused(file, iteration, *value);
    let subset = match (is_key_unused, is_value_unused) {
        (true, false) => "values",
        (false, true) => "keys",
        (true, true) | (false, false) => return,
    };
    let message = format!("when using only the {subset} of a dict use the `{subset}()` method");
    found.push_range(&file.place, iteration.site.range(call.func), message);
}

fn is_unused(file: &FileContext<'_>, iteration: Iteration<'_>, element: NodeId) -> bool {
    let ast = iteration.site.ast;
    let mut waiting = vec![element];
    while let Some(node) = waiting.pop() {
        let kind = ast.kind(node);
        if let NodeKind::Expr(Expr::Tuple { elts, .. }) = kind {
            waiting.extend(ast.list(*elts));
        } else if !matches!(kind, NodeKind::Expr(Expr::Name { .. }))
            || is_read(file, iteration, node)
        {
            return false;
        }
    }
    true
}

fn is_read(file: &FileContext<'_>, iteration: Iteration<'_>, name: NodeId) -> bool {
    let semantic = file.semantic;
    let Some((symbol, id)) = targets::binding_of(file, iteration.site, name) else {
        return true;
    };
    let binding = semantic.binding(id);
    let start = binding.range.start;
    let origin = inherited_from(file, symbol, start);
    symbol.references.iter().any(|reference| {
        let reference = semantic.reference(*reference);
        let skipped = iteration.skipped;
        let is_in_iter =
            skipped.start <= reference.range.start && reference.range.start < skipped.end;
        targets::runs_later(file, reference.scope, binding.written_in)
            || (reference.range.start > origin && !(origin == start && is_in_iter))
    })
}
