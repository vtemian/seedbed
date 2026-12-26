use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use super::shared;
use crate::diagnostic::Diagnostics;
use crate::ruff::sites;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_COMPREHENSION_IN_CALL: Rule = Rule {
    name: "unnecessary-comprehension-in-call",
    summary: "a list or set comprehension passed to any or all",
    advice: "pass a generator expression",
    origin: Origin::Ruff("C419"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = shared::call(site.ast, site.node) else {
            continue;
        };
        if !call.keywords.is_empty() {
            continue;
        }
        let Some(first) = call.args.first().copied() else {
            continue;
        };
        let Some((kind, element, generators)) = comprehension(site.ast, first) else {
            continue;
        };
        if is_asynchronous(site.ast, element, generators)
            || shared::builtin_called(file, site, call.func, &["any", "all"]).is_none()
        {
            continue;
        }
        let message = format!("unnecessary {kind} comprehension");
        found.push_range(&file.place, site.range(first), message);
    }
}

fn comprehension(ast: &Ast, node: NodeId) -> Option<(&'static str, NodeId, &[NodeId])> {
    if let NodeKind::Expr(Expr::ListComp { elt, generators }) = ast.kind(node) {
        return Some(("list", *elt, ast.list(*generators)));
    }
    let NodeKind::Expr(Expr::SetComp { elt, generators }) = ast.kind(node) else {
        return None;
    };
    Some(("set", *elt, ast.list(*generators)))
}

fn is_asynchronous(ast: &Ast, element: NodeId, generators: &[NodeId]) -> bool {
    generators.iter().any(|node| {
        matches!(ast.kind(*node), NodeKind::Comprehension(generator) if generator.is_async != 0)
    }) || shared::any_within(ast, element, |node| {
        matches!(ast.kind(node), NodeKind::Expr(Expr::Await { .. }))
    })
}
