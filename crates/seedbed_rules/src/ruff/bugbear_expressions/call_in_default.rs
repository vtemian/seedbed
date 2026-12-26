use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Place;

use super::{parameters, shared};
use crate::diagnostic::Diagnostics;
use crate::ruff::immutability;
use crate::ruff::seen_name::{self, When};
use crate::ruff::sites::{self, Site};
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
        let when = seen_name::body_start(file, site.place(site.node));
        for parameter in parameters::with_defaults(site.ast, arguments) {
            if !parameter
                .annotation
                .is_some_and(|node| immutability::is_immutable_annotation(file, node, when))
            {
                check_default(file, site, (parameter.default, when), found);
            }
        }
    }
}

fn check_default(
    file: &FileContext<'_>,
    site: Site<'_>,
    (default, when): (NodeId, When),
    found: &mut Diagnostics,
) {
    let mut waiting = vec![default];
    while let Some(node) = waiting.pop() {
        if let NodeKind::Expr(Expr::Lambda { .. }) = site.ast.kind(node) {
            continue;
        }
        if let NodeKind::Expr(Expr::Call { func, .. }) = site.ast.kind(node)
            && !is_allowed(file, (site.place(*func), when))
        {
            found.push_range(&file.place, site.range(node), message(site.ast, *func));
        }
        waiting.extend(site.ast.children(node));
    }
}

fn is_allowed(file: &FileContext<'_>, func: (Place, When)) -> bool {
    immutability::is_mutable_callee(file, func)
        || immutability::is_immutable_callee(file, func)
        || immutability::is_immutable_newtype_call(file, func)
}

fn message(ast: &Ast, func: NodeId) -> String {
    let called = shared::dotted(ast, func).map_or_else(String::new, |name| format!(" `{name}`"));
    format!(
        "do not perform function call{called} in argument defaults; perform the call within \
         the function, or read the default from a module-level variable"
    )
}
