use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::{call_arguments, seen_name, sites};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const OS_PATH_COMMONPREFIX: Rule = Rule {
    name: "os-path-commonprefix",
    summary: "os.path.commonprefix compares characters",
    advice: "use os.path.commonpath",
    origin: Origin::Ruff("RUF071"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        if !seen_name::calls(file, site, "os.path.commonprefix") {
            continue;
        }
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        let message = "`os.path.commonprefix()` compares strings character-by-character";
        found.push_range(&file.place, site.range(call.func), message.to_owned());
    }
}
