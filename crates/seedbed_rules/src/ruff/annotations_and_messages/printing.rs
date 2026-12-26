use seedbed_project::Role;

use seedbed_python::NodeId;
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::{call_arguments, own_names};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const P_PRINT: Rule = Rule {
    name: "p-print",
    summary: "a pprint call",
    advice: "delete it or log the value",
    origin: Origin::Ruff("T203"),
    exempt_roles: &[],
    check: Check::File(check_p_print),
};

pub(super) const PRINT: Rule = Rule {
    name: "print",
    summary: "a print call",
    advice: "delete it or log the value",
    origin: Origin::Ruff("T201"),
    exempt_roles: &[Role::Script],
    check: Check::File(check_print),
};

fn check_p_print(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, ("pprint.pprint", "stream"), found);
}

fn check_print(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, ("builtins.print", "file"), found);
}

fn check(file: &FileContext<'_>, (wanted, target): (&str, &str), found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        if !own_names::callee(file, site).is_some_and(|name| name.is(wanted)) {
            continue;
        }
        let elsewhere = call
            .keyword(target)
            .is_some_and(|(_, value)| !is_standard_stream(file, site, value));
        if !elsewhere {
            let name = wanted.rsplit('.').next().unwrap_or(wanted);
            let message = format!("{name} is called");
            found.push_range(&file.place, site.range(call.func), message);
        }
    }
}

fn is_standard_stream(file: &FileContext<'_>, site: Site<'_>, value: NodeId) -> bool {
    let is_none = matches!(
        site.ast.constant(value),
        Some(seedbed_python_ast::Constant::None)
    );
    is_none
        || own_names::name_of(file, site, value)
            .is_some_and(|name| name.is("sys.stdout") || name.is("sys.stderr"))
}
