use seedbed_python::{Arguments, Expr, ExprContext, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use super::shared::{self, Call};
use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_MAP: Rule = Rule {
    name: "unnecessary-map",
    summary: "a map of a lambda where a comprehension reads better",
    advice: "write a comprehension or generator expression",
    origin: Origin::Ruff("C417"),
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
        let names = &["map", "list", "set", "dict"];
        let Some(name) = shared::builtin_called(file, site, call.func, names) else {
            continue;
        };
        let kind = if name == "map" {
            if is_collected(file, site) || !maps_lambda(file, site, &call, false) {
                continue;
            }
            "generator expression".to_owned()
        } else {
            let [argument] = call.args else {
                continue;
            };
            let Some(inner) = shared::call(site.ast, *argument) else {
                continue;
            };
            if !maps_lambda(file, site, &inner, name == "dict") {
                continue;
            }
            format!("{name} comprehension")
        };
        let message = format!("unnecessary `map()` usage (rewrite using a {kind})");
        found.push_range(&file.place, site.range(site.node), message);
    }
}

fn is_collected(file: &FileContext<'_>, site: Site<'_>) -> bool {
    let mut parent = site.ast.parent(site.node);
    if let Some(node) = parent
        && matches!(site.ast.kind(node), NodeKind::Keyword(_))
    {
        parent = site.ast.parent(node);
    }
    parent
        .and_then(|node| shared::call(site.ast, node))
        .is_some_and(|outer| {
            shared::builtin_called(file, site, outer.func, &["list", "set", "dict"]).is_some()
        })
}

fn maps_lambda(file: &FileContext<'_>, site: Site<'_>, call: &Call<'_>, needs_pair: bool) -> bool {
    let ast = site.ast;
    let Some((first, iterables)) = call.args.split_first() else {
        return false;
    };
    let NodeKind::Expr(Expr::Lambda { args, body }) = ast.kind(*first) else {
        return false;
    };
    call.keywords.is_empty()
        && shared::builtin_called(file, site, call.func, &["map"]).is_some()
        && (!needs_pair || is_pair(ast, *body))
        && !contains_yield(ast, *body)
        && !iterables.iter().any(|iterable| rebinds(ast, *iterable))
        && takes_one_plain_parameter(ast, *args)
            .is_some_and(|parameter| !is_bound_late(ast, *body, &parameter))
}

fn is_pair(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Tuple { elts, .. } | Expr::List { elts, .. })
            if ast.list(*elts).len() == 2
    )
}

fn contains_yield(ast: &Ast, body: NodeId) -> bool {
    shared::any_within(ast, body, |node| {
        matches!(
            ast.kind(node),
            NodeKind::Expr(Expr::Yield { .. } | Expr::YieldFrom { .. })
        )
    })
}

fn rebinds(ast: &Ast, iterable: NodeId) -> bool {
    matches!(ast.kind(iterable), NodeKind::Expr(Expr::Starred { .. }))
        || shared::any_within(ast, iterable, |node| {
            matches!(ast.kind(node), NodeKind::Expr(Expr::NamedExpr { .. }))
        })
}

fn takes_one_plain_parameter(ast: &Ast, arguments: NodeId) -> Option<String> {
    let NodeKind::Arguments(arguments) = ast.kind(arguments) else {
        return None;
    };
    let [only] = ast.list(arguments.args) else {
        return None;
    };
    if parameters(ast, arguments).count() != 1 || !ast.list(arguments.defaults).is_empty() {
        return None;
    }
    let NodeKind::Arg(parameter) = ast.kind(*only) else {
        return None;
    };
    Some(ast.identifier(parameter.arg).into_owned())
}

fn parameters<'ast>(
    ast: &'ast Ast,
    arguments: &'ast Arguments,
) -> impl Iterator<Item = NodeId> + 'ast {
    ast.list(arguments.posonlyargs)
        .iter()
        .chain(ast.list(arguments.args))
        .chain(ast.list(arguments.kwonlyargs))
        .copied()
        .chain(arguments.vararg)
        .chain(arguments.kwarg)
}

fn declares(ast: &Ast, arguments: NodeId, name: &str) -> bool {
    let NodeKind::Arguments(arguments) = ast.kind(arguments) else {
        return false;
    };
    parameters(ast, arguments).any(|node| {
        matches!(ast.kind(node), NodeKind::Arg(parameter) if ast.identifier(parameter.arg) == name)
    })
}

fn is_bound_late(ast: &Ast, body: NodeId, parameter: &str) -> bool {
    let mut waiting = vec![(body, false, false)];
    while let Some((node, is_nested, is_shadowed)) = waiting.pop() {
        let mut inside = (is_nested, is_shadowed);
        if let NodeKind::Expr(Expr::Lambda { args, .. }) = ast.kind(node) {
            inside = (true, is_shadowed || declares(ast, *args, parameter));
        }
        if let NodeKind::Expr(Expr::Name {
            id,
            ctx: ExprContext::Load,
        }) = ast.kind(node)
            && is_nested
            && !is_shadowed
            && ast.identifier(*id) == parameter
        {
            return true;
        }
        waiting.extend(ast.children(node).map(|child| (child, inside.0, inside.1)));
    }
    false
}
