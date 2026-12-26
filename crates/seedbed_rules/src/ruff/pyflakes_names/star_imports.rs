use seedbed_python_semantic::{ScopeKind, StarImport, Target};

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::ruff::pyflakes_names::undefined;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNDEFINED_LOCAL_WITH_IMPORT_STAR: Rule = Rule {
    name: "undefined-local-with-import-star",
    summary: "a star import",
    advice: "import the names you use",
    origin: Origin::Ruff("F403"),
    exempt_roles: &[],
    check: Check::File(stars),
};

pub(super) const UNDEFINED_LOCAL_WITH_IMPORT_STAR_USAGE: Rule = Rule {
    name: "undefined-local-with-import-star-usage",
    summary: "a name that may come from a star import",
    advice: "import the name explicitly",
    origin: Origin::Ruff("F405"),
    exempt_roles: &[],
    check: Check::File(usages),
};

pub(super) const UNDEFINED_LOCAL_WITH_NESTED_IMPORT_STAR_USAGE: Rule = Rule {
    name: "undefined-local-with-nested-import-star-usage",
    summary: "a star import inside a function or a class",
    advice: "move the import to the module",
    origin: Origin::Ruff("F406"),
    exempt_roles: &[],
    check: Check::File(nested),
};

fn stars(file: &FileContext<'_>, found: &mut Diagnostics) {
    for star in file.semantic.star_imports() {
        if let Some(module) = imported(star) {
            let message = format!("`from {module} import *` hides which names are defined");
            found.push(file, star.node, message);
        }
    }
}

fn nested(file: &FileContext<'_>, found: &mut Diagnostics) {
    for star in file.semantic.star_imports() {
        if file.semantic.scope(star.scope).kind == ScopeKind::Module {
            continue;
        }
        if let Some(module) = imported(star) {
            let message = format!("`from {module} import *` is only allowed at module level");
            found.push(file, star.node, message);
        }
    }
}

fn imported(star: &StarImport) -> Option<String> {
    let module = star.module.as_deref();
    (module != Some("__future__")).then(|| binding_facts::module_text(star.level, module))
}

fn usages(file: &FileContext<'_>, found: &mut Diagnostics) {
    if file.semantic.star_imports().next().is_none() {
        return;
    }
    let linear = binding_facts::linear(file);
    for ((_, reference), target) in file.semantic.references().zip(linear.targets()) {
        if *target == Target::Starred {
            let name = file.semantic.name(reference.name);
            let message = format!("`{name}` may be undefined, or come from a star import");
            let range = undefined::range(file, reference);
            found.push_range(&file.place, range, message);
        }
    }
    for export in linear.exported() {
        if export.target == Target::Starred {
            let name = &export.name;
            let message = format!("`{name}` may be undefined, or come from a star import");
            found.push_range(&file.place, export.range, message);
        }
    }
}
