use seedbed_python::NodeKind;
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const NON_ASCII_IMPORT_NAME: Rule = Rule {
    name: "non-ascii-import-name",
    summary: "an imported module or alias with a non-ASCII name",
    advice: "use an ASCII alias",
    origin: Origin::Ruff("PLC2403"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if file.ast.source().is_ascii() {
        return;
    }
    for statement in file.ast.of_kinds(&[NodeType::Import, NodeType::ImportFrom]) {
        for child in file.ast.children(statement) {
            let NodeKind::Alias(alias) = file.ast.kind(child) else {
                continue;
            };
            let range = alias.asname.unwrap_or(alias.name);
            let name = file.ast.identifier(range);
            if name.is_ascii() {
                continue;
            }
            let what = match alias.asname {
                Some(_) => "module alias",
                None => "module name",
            };
            let message = format!("{what} {name} contains a non-ASCII character");
            found.push_range(&file.place, range, message);
        }
    }
}
