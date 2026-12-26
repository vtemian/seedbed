use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Field, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::comparable::same;
use crate::ruff::sites::{self, Site};
use crate::ruff::typed_bindings::{self, Wanted};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const DICT_INDEX_MISSING_ITEMS: Rule = Rule {
    name: "dict-index-missing-items",
    summary: "a dictionary value looked up by the key while looping over the dictionary",
    advice: "loop over .items()",
    origin: Origin::Ruff("PLC0206"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy)]
struct Looped<'file> {
    site: Site<'file>,
    target: NodeId,
    iterable: NodeId,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for kind in [NodeType::For, NodeType::AsyncFor] {
        for site in sites::of_kind(file, kind) {
            check_loop(file, site, found);
        }
    }
}

fn check_loop(file: &FileContext<'_>, site: Site<'_>, found: &mut Diagnostics) {
    let NodeKind::Stmt(Stmt::For { target, iter, .. } | Stmt::AsyncFor { target, iter, .. }) =
        site.ast.kind(site.node)
    else {
        return;
    };
    let looped = Looped {
        site,
        target: *target,
        iterable: *iter,
    };
    let Some(name) = looped_dictionary(file, looped) else {
        return;
    };
    if looks_up(looped, &name) {
        let start = target_start(looped);
        let range = seedbed_python::TextRange {
            start,
            end: site.range(*iter).end,
        };
        let message =
            format!("value read from {name} inside a loop over it: loop over {name}.items()");
        found.push_range(&file.place, range, message);
    }
}

fn looped_dictionary(file: &FileContext<'_>, looped: Looped<'_>) -> Option<String> {
    let ast = looped.site.ast;
    let written = |node| {
        let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) else {
            return None;
        };
        Some(ast.identifier(*id).into_owned())
    };
    let checked = |node| {
        let is_dict = typed_bindings::only_names(file, looped.site.place(node), Wanted::Dict);
        if is_dict { written(node) } else { None }
    };
    let iterable = ast.kind(looped.iterable);
    if matches!(iterable, NodeKind::Expr(Expr::Name { .. })) {
        return checked(looped.iterable);
    }
    if let NodeKind::Expr(Expr::Call { func, .. }) = iterable
        && let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(*func)
        && ast.identifier(*attr) == "keys"
    {
        return checked(*value);
    }
    if let NodeKind::Expr(Expr::NamedExpr { target, value }) = iterable
        && matches!(ast.kind(*value), NodeKind::Expr(Expr::Dict { .. }))
    {
        return written(*target);
    }
    None
}

fn looks_up(looped: Looped<'_>, name: &str) -> bool {
    let ast = looped.site.ast;
    let mut waiting: Vec<NodeId> = ast
        .children(looped.site.node)
        .filter(|child| ast.field(*child) == Some(Field::Body))
        .collect();
    while let Some(node) = waiting.pop() {
        if let NodeKind::Expr(Expr::Subscript {
            value,
            slice,
            ctx: ExprContext::Load,
        }) = ast.kind(node)
        {
            let is_dictionary = matches!(ast.kind(*value),
                NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == name);
            if is_dictionary && same(ast, *slice, looped.target) {
                return true;
            }
            continue;
        }
        waiting.extend(ast.children(node));
    }
    false
}

fn target_start(looped: Looped<'_>) -> usize {
    let ast = looped.site.ast;
    let whole = ast.range(looped.site.node);
    let written = ast.text(whole);
    let Some(keyword) = written.find("for") else {
        return looped.site.range(looped.target).start;
    };
    let mut at = keyword + "for".len();
    let bytes = written.as_bytes();
    while let Some(byte) = bytes.get(at) {
        match byte {
            b' ' | b'\t' | b'\x0c' | b'\r' | b'\n' | b'\\' => at += 1,
            b'#' => {
                while bytes
                    .get(at)
                    .is_some_and(|byte| !matches!(byte, b'\n' | b'\r'))
                {
                    at += 1;
                }
            }
            _other => break,
        }
    }
    whole.start + at
}
