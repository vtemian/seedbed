use seedbed_python::{NodeKind, Stmt};

use super::parameters;
use crate::diagnostic::Diagnostics;
use crate::ruff::immutability;
use crate::ruff::seen_name::When;
use crate::ruff::target_version;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MUTABLE_ARGUMENT_DEFAULT: Rule = Rule {
    name: "mutable-argument-default",
    summary: "a mutable value as the default of a parameter",
    advice: "default to None and build the value inside the function",
    origin: Origin::Ruff("B006"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if target_version::is_stub(file) {
        return;
    }
    for function in file.ast.functions() {
        let NodeKind::Stmt(Stmt::FunctionDef { args, .. } | Stmt::AsyncFunctionDef { args, .. }) =
            file.ast.kind(function)
        else {
            continue;
        };
        let NodeKind::Arguments(arguments) = file.ast.kind(*args) else {
            continue;
        };
        for parameter in parameters::with_defaults(file.ast, arguments) {
            if immutability::is_mutable_value(file, parameter.default, When::After(function))
                && !parameter.annotation.is_some_and(|node| {
                    immutability::is_immutable_annotation(file, node, When::After(function))
                })
            {
                let message = "do not use mutable data structures for argument defaults";
                found.push(file, parameter.default, message.to_owned());
            }
        }
    }
}
