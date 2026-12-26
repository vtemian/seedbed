use seedbed_python_ast::NodeType;

use super::shared;
use crate::diagnostic::Diagnostics;
use crate::ruff::resolved_names;
use crate::ruff::sites;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNRELIABLE_CALLABLE_CHECK: Rule = Rule {
    name: "unreliable-callable-check",
    summary: "a test for callability through the __call__ attribute",
    advice: "use callable(x)",
    origin: Origin::Ruff("B004"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some((func, args, [])) = shared::call_parts(site.ast, site.node) else {
            continue;
        };
        let [_, attribute, rest @ ..] = args else {
            continue;
        };
        if shared::text(site.ast, *attribute).as_deref() != Some("__call__") {
            continue;
        }
        let is_probe = (rest.is_empty()
            && resolved_names::is_builtin_named(file, site.place(func), "hasattr"))
            || (rest.len() <= 1
                && resolved_names::is_builtin_named(file, site.place(func), "getattr"));
        if is_probe {
            let message = "using `hasattr(x, \"__call__\")` to test if x is callable is \
                           unreliable; use `callable(x)`";
            found.push_range(&file.place, site.range(site.node), message.to_owned());
        }
    }
}
