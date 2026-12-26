use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use super::shared;
use crate::diagnostic::Diagnostics;
use crate::ruff::comparable;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_GENERATOR_LIST: Rule = Rule {
    name: "unnecessary-generator-list",
    summary: "a generator passed to list()",
    advice: "write a list comprehension, or list(iterable)",
    origin: Origin::Ruff("C400"),
    exempt_roles: &[],
    check: Check::File(check_list),
};

pub(super) const UNNECESSARY_GENERATOR_SET: Rule = Rule {
    name: "unnecessary-generator-set",
    summary: "a generator passed to set()",
    advice: "write a set comprehension, or set(iterable)",
    origin: Origin::Ruff("C401"),
    exempt_roles: &[],
    check: Check::File(check_set),
};

pub(super) const UNNECESSARY_GENERATOR_DICT: Rule = Rule {
    name: "unnecessary-generator-dict",
    summary: "a generator of pairs passed to dict()",
    advice: "write a dict comprehension",
    origin: Origin::Ruff("C402"),
    exempt_roles: &[],
    check: Check::File(check_dict),
};

fn check_list(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_collection(file, "list", found);
}

fn check_set(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_collection(file, "set", found);
}

fn check_collection(file: &FileContext<'_>, name: &str, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = shared::call(site.ast, site.node) else {
            continue;
        };
        let Some(argument) = shared::lone_argument(site.ast, &call, name) else {
            continue;
        };
        let Some((element, generators)) = generator(site.ast, argument) else {
            continue;
        };
        if !shared::builtin_is_visible(file, site, call.func, name) {
            continue;
        }
        let rewrite = if repeats_target(site, element, generators) {
            format!("`{name}()`")
        } else {
            format!("a {name} comprehension")
        };
        let message = format!("unnecessary generator (rewrite using {rewrite})");
        found.push_range(&file.place, site.range(site.node), message);
    }
}

fn generator(ast: &Ast, node: NodeId) -> Option<(NodeId, &[NodeId])> {
    let NodeKind::Expr(Expr::GeneratorExp { elt, generators }) = ast.kind(node) else {
        return None;
    };
    Some((*elt, ast.list(*generators)))
}

fn repeats_target(site: Site<'_>, element: NodeId, generators: &[NodeId]) -> bool {
    let [only] = generators else {
        return false;
    };
    let NodeKind::Comprehension(comprehension) = site.ast.kind(*only) else {
        return false;
    };
    site.ast.list(comprehension.ifs).is_empty()
        && comprehension.is_async == 0
        && comparable::same(site.ast, element, comprehension.target)
}

fn check_dict(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = shared::call(site.ast, site.node) else {
            continue;
        };
        let Some(argument) = shared::lone_argument(site.ast, &call, "dict") else {
            continue;
        };
        let Some((element, _)) = generator(site.ast, argument) else {
            continue;
        };
        let NodeKind::Expr(Expr::Tuple { elts, .. }) = site.ast.kind(element) else {
            continue;
        };
        let elements = site.ast.list(*elts);
        let is_pair = elements.len() == 2
            && !elements
                .iter()
                .any(|node| matches!(site.ast.kind(*node), NodeKind::Expr(Expr::Starred { .. })));
        if is_pair {
            let message = "unnecessary generator (rewrite as a dict comprehension)";
            found.push_range(&file.place, site.range(site.node), message.to_owned());
        }
    }
}
