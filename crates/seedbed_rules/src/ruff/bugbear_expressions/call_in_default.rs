use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use super::{parameters, shared};
use crate::diagnostic::Diagnostics;
use crate::ruff::immutability::{self, Seen};
use crate::ruff::sites::{self, Site};
use crate::ruff::star_builtins;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const FUNCTION_CALL_IN_DEFAULT_ARGUMENT: Rule = Rule {
    name: "function-call-in-default-argument",
    summary: "a function call in the default of a parameter",
    advice: "call inside the function, or read a module-level constant",
    origin: Origin::Ruff("B008"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Arguments) {
        let NodeKind::Arguments(arguments) = site.ast.kind(site.node) else {
            continue;
        };
        for parameter in parameters::with_defaults(site.ast, arguments) {
            if !parameter.annotation.is_some_and(|node| {
                immutability::is_immutable_annotation(file, node, Seen::FromBody)
            }) {
                check_default(file, site, parameter.default, found);
            }
        }
    }
}

fn check_default(file: &FileContext<'_>, site: Site<'_>, default: NodeId, found: &mut Diagnostics) {
    let mut waiting = vec![default];
    while let Some(node) = waiting.pop() {
        if let NodeKind::Expr(Expr::Lambda { .. }) = site.ast.kind(node) {
            continue;
        }
        if let NodeKind::Expr(Expr::Call { func, .. }) = site.ast.kind(node)
            && !is_allowed(file, site, *func)
        {
            found.push_range(&file.place, site.range(node), message(site.ast, *func));
        }
        waiting.extend(site.ast.children(node));
    }
}

fn is_allowed(file: &FileContext<'_>, site: Site<'_>, func: NodeId) -> bool {
    if site.quoted.is_some() {
        return star_builtins::name_at(file, site, func)
            .is_some_and(|name| immutability::is_allowed_default(&name));
    }
    immutability::is_mutable_callee(file, func, Seen::FromBody)
        || immutability::is_immutable_callee(file, func, Seen::FromBody)
        || immutability::is_immutable_newtype_call(file, func, Seen::FromBody)
}

fn message(ast: &Ast, func: NodeId) -> String {
    let called = shared::dotted(ast, func).map_or_else(String::new, |name| format!(" `{name}`"));
    format!(
        "do not perform function call{called} in argument defaults; perform the call within \
         the function, or read the default from a module-level variable"
    )
}
