use seedbed_python::NodeId;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::pylint_hazards::calls;
use crate::ruff::trees::Tree;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;
pub(super) const SHALLOW_COPY_ENVIRON: Rule = Rule {
    name: "shallow-copy-environ",
    summary: "copy.copy of os.environ",
    advice: "use os.environ.copy()",
    origin: Origin::Ruff("PLW1507"),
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
    let [argument] = call.args else {
        return;
    };
    if !call.keywords.is_empty() || !calls::calls_imported(file, tree, node, &["copy.copy"]) {
        return;
    }
    if calls::imported_is(file, tree, *argument, &["os.environ"]) {
        let message = "shallow copy of `os.environ` via `copy.copy(os.environ)`".to_owned();
        found.push_range(&file.place, tree.range(node), message);
    }
}
