use seedbed_python::NodeId;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::literals;
use crate::ruff::pylint_hazards::calls;
use crate::ruff::trees::Tree;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;
pub(super) const SUBPROCESS_POPEN_PREEXEC_FN: Rule = Rule {
    name: "subprocess-popen-preexec-fn",
    summary: "a preexec_fn argument to subprocess.Popen",
    advice: "use start_new_session or process_group",
    origin: Origin::Ruff("PLW1509"),
    exempt_roles: &[],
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
    let Some((keyword, value)) = call.keyword("preexec_fn") else {
        return;
    };
    if literals::is_none(tree.ast, value) {
        return;
    }
    if calls::calls_imported(file, tree, node, &["subprocess.Popen"]) {
        let message = "`preexec_fn` argument is unsafe when using threads".to_owned();
        found.push_range(&file.place, tree.range(keyword), message);
    }
}
