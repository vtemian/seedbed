use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::python_type::{self, PythonType, Resolved};
use crate::ruff::ruff_misc::builtin_names::builtin_among;
use crate::ruff::sites::{self, Site};
use crate::ruff::typed_bindings::{self, Wanted};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_ROUND: Rule = Rule {
    name: "unnecessary-round",
    summary: "round() of a value that is already an integer",
    advice: "use the value itself",
    origin: Origin::Ruff("RUF057"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        let Some(number) = rounded(site, call) else {
            continue;
        };
        if builtin_among(file, site, call.func, &["builtins.round"])
            && is_integer(file, site, number)
        {
            let message = "value being rounded is already an integer".to_owned();
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn rounded(site: Site<'_>, call: Call<'_>) -> Option<NodeId> {
    let is_spread = call.has_starred() || call.has_double_starred();
    if call.args.len() + call.keywords.len() > 2 || is_spread {
        return None;
    }
    let number = call.argument("number", 0)?;
    let keeps_integer = match call.argument("ndigits", 1) {
        None => true,
        Some(digits) => match site.ast.constant(digits) {
            Some(Constant::None) => true,
            Some(Constant::Integer(value)) => value
                .small()
                .is_some_and(|value| i64::try_from(value).is_ok()),
            Some(_) | None => false,
        },
    };
    keeps_integer.then_some(number)
}

fn is_integer(file: &FileContext<'_>, site: Site<'_>, number: NodeId) -> bool {
    if matches!(site.ast.kind(number), NodeKind::Expr(Expr::Name { .. })) {
        return typed_bindings::only_names(file, site.place(number), Wanted::Int);
    }
    python_type::of(site.ast, number) == Resolved::Atom(PythonType::Integer)
}
