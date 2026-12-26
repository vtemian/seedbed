use seedbed_python_semantic::{BindingId, BindingKind, ScopeKind};

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const REDEFINED_ARGUMENT_FROM_LOCAL: Rule = Rule {
    name: "redefined-argument-from-local",
    summary: "a loop, with or except name that reuses the name of a parameter",
    advice: "use another name",
    origin: Origin::Ruff("PLR1704"),
    exempt_roles: &[],
    check: Check::File(check_redefined_argument_from_local),
};

fn check_redefined_argument_from_local(file: &FileContext<'_>, found: &mut Diagnostics) {
    for pair in binding_facts::linear(file).shadowings() {
        report_if_redefined(file, (pair.later, pair.earlier), found);
    }
}

fn report_if_redefined(
    file: &FileContext<'_>,
    (later, earlier): (BindingId, BindingId),
    found: &mut Diagnostics,
) {
    let semantic = file.semantic;
    let binding = semantic.binding(later);
    let is_local = matches!(
        binding.kind,
        BindingKind::For | BindingKind::With | BindingKind::ExceptHandler
    );
    if !is_local || semantic.binding(earlier).kind != BindingKind::Parameter {
        return;
    }
    let scope = semantic.scope(binding.written_in).kind;
    let name = semantic.name(binding.name);
    if scope == ScopeKind::Generator || binding_facts::is_dummy(name) {
        return;
    }
    let message = format!("redefining the argument `{name}` with a local name");
    found.push_range(&file.place, binding.range, message);
}
