use seedbed_python::{NodeKind, Stmt};

use crate::diagnostic::Diagnostics;
use crate::measures;
use crate::message::Message;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const COMPLEX_STRUCTURE: Rule = Rule {
    name: "complex-structure",
    summary: "a function with more than 5 independent paths",
    advice: "split the function",
    origin: Origin::Ruff("C901"),
    exempt_roles: &[],
    check: Check::File(check_complex_structure),
};

fn check_complex_structure(file: &FileContext<'_>, found: &mut Diagnostics) {
    for function in file.ast.functions() {
        let complexity = measures::cyclomatic_complexity(file.ast, function);
        if complexity <= measures::MAX_COMPLEXITY {
            continue;
        }
        let NodeKind::Stmt(Stmt::FunctionDef { name, .. } | Stmt::AsyncFunctionDef { name, .. }) =
            file.ast.kind(function)
        else {
            continue;
        };
        let message = Message::default()
            .text(&file.ast.identifier(*name))
            .text(" is too complex (")
            .above_maximum(complexity)
            .text(&format!(" > {})", measures::MAX_COMPLEXITY));
        found.push_range(&file.place, *name, message);
    }
}
