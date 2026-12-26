use seedbed_python::NodeKind;
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::seen_name;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const FORMS: &[(&str, &str, usize)] = &[
    ("pytest.raises", "raises", 1),
    ("pytest.warns", "warns", 1),
    ("pytest.deprecated_call", "deprecated_call", 0),
];

pub(super) const LEGACY_FORM_PYTEST_RAISES: Rule = Rule {
    name: "legacy-form-pytest-raises",
    summary: "pytest.raises called with the function as an argument",
    advice: "use pytest.raises as a context manager",
    origin: Origin::Ruff("RUF061"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        let Some(name) = seen_name::callee(file, site) else {
            continue;
        };
        let form = FORMS.iter().find(|(path, _, _)| name.is(path));
        let Some((_, form, position)) = form else {
            continue;
        };
        if call.argument("func", *position).is_none() || is_context_manager(site) {
            continue;
        }
        let message = format!("use context-manager form of `pytest.{form}()`");
        found.push_range(&file.place, site.range(site.node), message);
    }
}

fn is_context_manager(site: Site<'_>) -> bool {
    site.ast.parent(site.node).is_some_and(|parent| {
        matches!(
            site.ast.kind(parent),
            NodeKind::WithItem(item) if item.context_expr.0 == site.node.0
        )
    })
}
