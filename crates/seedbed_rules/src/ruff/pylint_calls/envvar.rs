use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::python_type::{self, PythonType, Resolved};
use crate::ruff::{call_arguments, seen_module, seen_name, sites};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const INVALID_ENVVAR_VALUE: Rule = Rule {
    name: "invalid-envvar-value",
    summary: "an os.getenv key that is not a string",
    advice: "pass the variable name as a str",
    origin: Origin::Ruff("PLE1507"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        if !seen_name::calls(file, site, "os.getenv") || !seen_module::is_seen(file, site, "os") {
            continue;
        }
        let Some(key) =
            call_arguments::call(site.ast, site.node).and_then(|call| call.argument("key", 0))
        else {
            continue;
        };
        if matches!(
            python_type::of(site.ast, key),
            Resolved::Unknown | Resolved::Atom(PythonType::String)
        ) {
            continue;
        }
        let message = "invalid type for initial `os.getenv` argument; expected `str`";
        found.push_range(&file.place, site.range(key), message.to_owned());
    }
}
