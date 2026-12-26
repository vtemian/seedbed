use seedbed_project::Role;
use seedbed_python::NodeId;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::pylint_hazards::calls;
use crate::ruff::trees::Tree;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;
pub(super) const SUBPROCESS_RUN_WITHOUT_CHECK: Rule = Rule {
    name: "subprocess-run-without-check",
    summary: "subprocess.run without a check argument",
    advice: "pass check=True, or check=False to mean it",
    origin: Origin::Ruff("PLW1510"),
    exempt_roles: &[Role::Test],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (tree, node) in calls::calls(file) {
        check_call(file, (tree, node), found);
    }
}

fn check_call(file: &FileContext<'_>, (tree, node): (Tree<'_>, NodeId), found: &mut Diagnostics) {
    let Some(call) = call_arguments::call(tree.ast, node) else {
        return;
    };
    if !calls::calls_imported(file, tree, node, &["subprocess.run"]) {
        return;
    }
    if call.keyword("check").is_none() {
        let message = "`subprocess.run` without explicit `check` argument".to_owned();
        found.push_range(&file.place, tree.range(call.func), message);
    }
}
