use seedbed_python_semantic::Target;

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNDEFINED_EXPORT: Rule = Rule {
    name: "undefined-export",
    summary: "a name in __all__ that the module does not define",
    advice: "define the name or take it out of __all__",
    origin: Origin::Ruff("F822"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if file.place.path.ends_with("__init__.py") {
        return;
    }
    for export in binding_facts::linear(file).exported() {
        if export.target == Target::Undefined {
            let message = format!("undefined name `{}` in `__all__`", export.name);
            found.push_range(&file.place, export.range, message);
        }
    }
}
