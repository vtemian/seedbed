use seedbed_python::NodeId;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::pylint_hazards::calls;
use crate::ruff::python_type::{self, PythonType};
use crate::ruff::trees::Tree;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;
pub(super) const INVALID_ENVVAR_DEFAULT: Rule = Rule {
    name: "invalid-envvar-default",
    summary: "an environment variable default that is not a str or None",
    advice: "pass the default as a string",
    origin: Origin::Ruff("PLW1508"),
    exempt_roles: &[],
    check: Check::File(check),
};

const READERS: &[&str] = &["os.getenv", "os.environ.get"];

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (tree, node) in calls::calls(file) {
        check_call(file, (tree, node), found);
    }
}

fn check_call(file: &FileContext<'_>, (tree, node): (Tree<'_>, NodeId), found: &mut Diagnostics) {
    let Some(call) = call_arguments::call(tree.ast, node) else {
        return;
    };
    let Some(default) = call.argument("default", 1) else {
        return;
    };
    if !calls::calls_imported(file, tree, node, READERS) {
        return;
    }
    if !python_type::may_be(tree.ast, default, &[PythonType::String, PythonType::None]) {
        let message = "invalid type for an environment variable default, expected `str` or `None`";
        found.push_range(&file.place, tree.range(default), message.to_owned());
    }
}
