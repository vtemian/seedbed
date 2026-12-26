use seedbed_python::TextRange;

use crate::diagnostic::Diagnostics;
use crate::ruff::known_stdlib;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const DEFAULT_MINOR: u32 = 14;

pub(super) const STDLIB_MODULE_SHADOWING: Rule = Rule {
    name: "stdlib-module-shadowing",
    summary: "a module named like a standard library module",
    advice: "rename the module",
    origin: Origin::Ruff("A005"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let Some(name) = top_module(file.place.path) else {
        return;
    };
    let is_private = name.starts_with('_') && !name.starts_with("__");
    let minor = file
        .config
        .target
        .map_or(DEFAULT_MINOR, |target| target.minor);
    if !is_private && known_stdlib::is_known(minor, name) {
        let message = format!("module `{name}` shadows a standard library module");
        found.push_range(&file.place, TextRange { start: 0, end: 0 }, message);
    }
}

fn top_module(path: &str) -> Option<&str> {
    let path = path.strip_suffix(".py")?;
    let path = path.strip_prefix("src/").unwrap_or(path);
    let module = match path.rsplit_once('/') {
        Some((parent, "__init__" | "__main__")) => parent,
        None if matches!(path, "__init__" | "__main__") => return None,
        Some(_) | None => path,
    };
    (!module.contains('/')).then_some(module)
}
