use seedbed_python::{NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::resolved_names;
use crate::ruff::seen_name;
use crate::ruff::target_version;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const REPLACE_STR_ENUM: Rule = Rule {
    name: "replace-str-enum",
    summary: "a class that inherits both str and Enum",
    advice: "inherit from enum.StrEnum",
    origin: Origin::Ruff("UP042"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 11) {
        return;
    }
    for class in file.ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef { name, bases, .. }) = file.ast.kind(class) else {
            continue;
        };
        let bases = file.ast.list(*bases);
        if bases.len() < 2 {
            continue;
        }
        let named: Vec<_> = bases
            .iter()
            .filter_map(|base| seen_name::qualified_name(file, Place::file(*base)))
            .collect();
        if named
            .iter()
            .any(|base| resolved_names::builtin_member(base) == Some("str"))
            && named.iter().any(|base| base.is("enum.Enum"))
        {
            let message = format!(
                "class {} inherits from both `str` and `enum.Enum`",
                file.ast.identifier(*name)
            );
            found.push_range(&file.place, *name, message);
        }
    }
}
