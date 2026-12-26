use seedbed_python::{NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::resolved_names;
use crate::ruff::seen_name::When;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const USELESS_CLASS_METACLASS_TYPE: Rule = Rule {
    name: "useless-class-metaclass-type",
    summary: "metaclass=type in a class definition",
    advice: "remove the keyword",
    origin: Origin::Ruff("UP050"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for class in file.ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef { name, keywords, .. }) = file.ast.kind(class) else {
            continue;
        };
        for keyword in file.ast.list(*keywords) {
            let Some((Some(arg), value)) = call_arguments::keyword_parts(file.ast, *keyword) else {
                continue;
            };
            if file.ast.identifier(arg) == "metaclass"
                && resolved_names::is_builtin_when(
                    file,
                    (Place::file(value), When::After(class)),
                    "type",
                )
            {
                let name = file.ast.identifier(*name);
                let message = format!("class {name} uses metaclass=type, which is redundant");
                found.push(file, *keyword, message);
            }
        }
    }
}
