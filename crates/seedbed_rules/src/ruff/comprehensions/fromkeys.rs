use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Resolution;

use super::shared;
use crate::diagnostic::Diagnostics;
use crate::ruff::comparable;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_DICT_COMPREHENSION_FOR_ITERABLE: Rule = Rule {
    name: "unnecessary-dict-comprehension-for-iterable",
    summary: "a dict comprehension that gives every key the same value",
    advice: "use dict.fromkeys",
    origin: Origin::Ruff("C420"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::DictComp) {
        let ast = site.ast;
        let NodeKind::Expr(Expr::DictComp {
            key,
            value,
            generators,
        }) = ast.kind(site.node)
        else {
            continue;
        };
        let [only] = ast.list(*generators) else {
            continue;
        };
        let NodeKind::Comprehension(comprehension) = ast.kind(*only) else {
            continue;
        };
        if !ast.list(comprehension.ifs).is_empty()
            || comprehension.is_async != 0
            || !comparable::same(ast, comprehension.target, *key)
            || has_side_effects(ast, comprehension.target)
            || !is_constant_like(ast, *value)
            || refers_inside(file, site, *value)
        {
            continue;
        }
        let message = "unnecessary dict comprehension for iterable; use `dict.fromkeys` instead";
        found.push_range(&file.place, site.range(site.node), message.to_owned());
    }
}

fn has_side_effects(ast: &Ast, target: NodeId) -> bool {
    shared::any_within(ast, target, |node| {
        matches!(
            ast.kind(node),
            NodeKind::Expr(Expr::Attribute { .. } | Expr::Subscript { .. } | Expr::Slice { .. })
        )
    })
}

fn is_constant_like(ast: &Ast, value: NodeId) -> bool {
    !shared::any_within(ast, value, |node| {
        matches!(
            ast.kind(node),
            NodeKind::Expr(
                Expr::Lambda { .. }
                    | Expr::List { .. }
                    | Expr::Dict { .. }
                    | Expr::Set { .. }
                    | Expr::ListComp { .. }
                    | Expr::SetComp { .. }
                    | Expr::DictComp { .. }
                    | Expr::GeneratorExp { .. }
                    | Expr::Await { .. }
                    | Expr::Yield { .. }
                    | Expr::YieldFrom { .. }
                    | Expr::Call { .. }
                    | Expr::NamedExpr { .. }
            )
        )
    })
}

fn refers_inside(file: &FileContext<'_>, site: Site<'_>, value: NodeId) -> bool {
    let whole = site.ast.range(site.node);
    shared::any_within(site.ast, value, |node| {
        if !matches!(site.ast.kind(node), NodeKind::Expr(Expr::Name { .. })) {
            return false;
        }
        let Some(reference) = file.semantic.reference_at(site.place(node)) else {
            return false;
        };
        let Resolution::Symbol(symbol) = file.semantic.reference(reference).resolution else {
            return false;
        };
        file.semantic.symbol(symbol).bindings.iter().any(|binding| {
            let binding = file.semantic.binding(*binding);
            binding.place.quoted == site.quoted
                && binding.range.start >= whole.start
                && binding.range.end <= whole.end
        })
    })
}
