use crate::diagnostic::Diagnostics;
use crate::ruff::unused_locals;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNUSED_UNPACKED_VARIABLE: Rule = Rule {
    name: "unused-unpacked-variable",
    summary: "an unpacked local variable that is never used",
    advice: "prefix the name with an underscore",
    origin: Origin::Ruff("RUF059"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for binding in unused_locals::of(file) {
        if unused_locals::is_unpacked(file.ast, binding.place.node) {
            let name = file.semantic.name(binding.name);
            let message = format!("unpacked variable `{name}` is never used");
            found.push_range(&file.place, binding.range, message);
        }
    }
}
