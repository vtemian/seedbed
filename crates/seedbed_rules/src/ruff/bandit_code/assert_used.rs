use seedbed_project::Role;

use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::type_checking;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ASSERT: Rule = Rule {
    name: "assert",
    summary: "an assert statement",
    advice: "raise an explicit exception",
    origin: Origin::Ruff("S101"),
    exempt_roles: &[Role::Test],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::Assert) {
        if !type_checking::is_inside(file, node) {
            found.push(file, node, "use of `assert` detected".to_owned());
        }
    }
}
