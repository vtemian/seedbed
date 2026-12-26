use seedbed_project::{ProjectIndex, Role};

use crate::diagnostic::ProjectDiagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::ProjectContext;
use crate::structure::function::{
    Function, Owner, constant_of, functions, is_compound, is_placeholder, shared_definitions,
};

pub(crate) const ONE_LINERS: Rule = Rule {
    name: "one-liners",
    summary: "function of one statement that nothing passes by name",
    advice: "write the expression where it is used",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Script, Role::Migration],
    check: Check::Project(check),
};

fn check(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    let shared = shared_definitions(project);
    for function in functions(project).filter(is_one_statement) {
        if function.shares_its_name(&shared) || is_passed_by_name(project.index, &function) {
            continue;
        }
        let message = format!("'{}' is one statement", function.name);
        let subject = function.report_subject();
        found.push_named(function.file, function.definition.node, &subject, message);
    }
}

fn is_one_statement(function: &Function<'_>) -> bool {
    let [statement] = function.body else {
        return false;
    };
    let ast = function.file.ast;
    function.definition.decorators.is_empty()
        && !function.is_dunder()
        && !is_compound(ast.kind(*statement))
        && !is_placeholder(function.file, *statement)
        && constant_of(ast, *statement).is_none()
}

fn is_passed_by_name(index: &ProjectIndex, function: &Function<'_>) -> bool {
    let name = &function.definition.name;
    let may_be_value = |name: &str| index.is_value(name) || index.is_half_read(name);
    may_be_value(name)
        || function.owner() == Owner::Class && may_be_value(&format!(".{}", function.name))
        || index.is_ambiguous(name)
}
