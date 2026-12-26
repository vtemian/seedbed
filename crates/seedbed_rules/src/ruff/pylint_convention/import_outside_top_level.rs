use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{Place, ScopeKind};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const IMPORT_OUTSIDE_TOP_LEVEL: Rule = Rule {
    name: "import-outside-top-level",
    summary: "an import inside a function or class",
    advice: "move the import to the top of the file",
    origin: Origin::Ruff("PLC0415"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for statement in file.ast.of_kinds(&[NodeType::Import, NodeType::ImportFrom]) {
        let scope = file.semantic.scope_of(Place::file(statement));
        if scope.is_some_and(|scope| file.semantic.scope(scope).kind != ScopeKind::Module) {
            let message = "import should be at the top level of the file".to_owned();
            found.push(file, statement, message);
        }
    }
}
