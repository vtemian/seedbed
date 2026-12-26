use std::fs;
use std::path::{Path, PathBuf};

use seedbed_python::TextRange;

use super::casing::is_ignored;
use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const KEYWORDS: [&str; 35] = [
    "False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue",
    "def", "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import",
    "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while",
    "with", "yield",
];

pub(super) const INVALID_MODULE_NAME: Rule = Rule {
    name: "invalid-module-name",
    summary: "a module or package whose name cannot be imported in the usual way",
    advice: "rename it to lower case letters, digits and underscores",
    origin: Origin::Ruff("N999"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let (folder, file_name) = file
        .place
        .path
        .rsplit_once('/')
        .unwrap_or(("", file.place.path));
    let stem = file_name
        .rsplit_once('.')
        .map_or(file_name, |(stem, _)| stem);
    let folder = file.root.join(folder);
    let is_package_file = matches!(stem, "__init__" | "__main__");
    if !is_package_file && is_module_name(stem, &folder) || !is_package(&folder) {
        return;
    }
    let name = if is_package_file {
        let Some(name) = package_name(&folder) else {
            return;
        };
        if is_module_name(&name, &folder) {
            return;
        }
        name
    } else {
        stem.to_owned()
    };
    if !is_ignored(&name) {
        let start = TextRange { start: 0, end: 0 };
        found.push_range(&file.place, start, format!("invalid module name: `{name}`"));
    }
}

fn is_package(folder: &Path) -> bool {
    folder.join("__init__.py").is_file()
}

fn package_name(folder: &Path) -> Option<String> {
    let folder = fs::canonicalize(folder).ok()?;
    let top: Option<PathBuf> = folder
        .ancestors()
        .take_while(|folder| is_package(folder))
        .last()
        .map(Path::to_path_buf);
    Some(top?.file_name()?.to_string_lossy().into_owned())
}

fn is_module_name(name: &str, folder: &Path) -> bool {
    let is_migration = folder
        .file_name()
        .is_some_and(|folder| folder == "versions" || folder == "migrations");
    let is_plain = name
        .chars()
        .all(|letter| letter.is_ascii_lowercase() || letter.is_ascii_digit() || letter == '_');
    let is_started =
        is_migration || name.starts_with(|first: char| first.is_ascii_lowercase() || first == '_');
    is_plain && is_started && !KEYWORDS.contains(&name)
}
