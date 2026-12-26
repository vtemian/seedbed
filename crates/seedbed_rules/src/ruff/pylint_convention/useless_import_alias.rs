use std::path::Path;

use seedbed_python::NodeKind;
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::target_version;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const USELESS_IMPORT_ALIAS: Rule = Rule {
    name: "useless-import-alias",
    summary: "an import alias equal to the name",
    advice: "remove the alias",
    origin: Origin::Ruff("PLC0414"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if target_version::is_stub(file) || is_package_init(file) {
        return;
    }
    for statement in file.ast.of_kinds(&[NodeType::Import, NodeType::ImportFrom]) {
        for child in file.ast.children(statement) {
            let NodeKind::Alias(alias) = file.ast.kind(child) else {
                continue;
            };
            if alias.asname.is_some_and(|asname| {
                file.ast.identifier(asname) == file.ast.identifier(alias.name)
            }) {
                let message = "import alias does not rename the original name".to_owned();
                found.push(file, child, message);
            }
        }
    }
}

fn is_package_init(file: &FileContext<'_>) -> bool {
    Path::new(&file.place.path)
        .file_name()
        .is_some_and(|name| name == "__init__.py")
}
