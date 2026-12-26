use crate::diagnostic::Diagnostics;
use crate::house::bound_names::{Bound, Form, first_bindings, is_dunder, report};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(crate) const PRIVATE_NAMES: Rule = Rule {
    name: "private-names",
    summary: "a name with a leading underscore",
    advice: "drop the leading underscore; what a module offers is what others import, not how a name is spelled",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for bound in first_bindings(file.ast, is_private) {
        let name = bound.name;
        let kind = if bound.form == Form::Function {
            "function"
        } else {
            "name"
        };
        let message = format!("{kind} {name} starts with an underscore");
        report(file, bound.node, message, found);
    }
}

fn is_private(bound: &Bound<'_>) -> bool {
    let name = &*bound.name;
    bound.form != Form::Parameter && name.starts_with('_') && name != "_" && !is_dunder(name)
}
