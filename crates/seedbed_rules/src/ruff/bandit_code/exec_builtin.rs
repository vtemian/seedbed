use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::{call_arguments, sites, star_builtins};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const EXEC_BUILTIN: Rule = Rule {
    name: "exec-builtin",
    summary: "a call of exec",
    advice: "dispatch explicitly instead of executing text",
    origin: Origin::Ruff("S102"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        if site.calls(file, "builtins.exec")
            || star_builtins::is_builtin(file, site, call.func, "exec")
        {
            let message = "use of `exec` detected".to_owned();
            found.push_range(&file.place, site.range(call.func), message);
        }
    }
}
