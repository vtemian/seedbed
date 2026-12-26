use seedbed_project::Role;
use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const CASTS: [&str; 2] = ["typing.cast", "typing_extensions.cast"];
const MESSAGE: &str = "cast() tells the type checker something nobody checked; narrow with a test that fails loudly (`if value is None: raise ...`, `isinstance`) or fix the type where the value is made";

pub(crate) const NO_CAST: Rule = Rule {
    name: "no-cast",
    summary: "a call of typing.cast",
    advice: "a cast is a type: ignore with a nicer name; make the claim true at runtime instead",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Script, Role::Migration],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::Call) {
        if !is_cast(file, node) {
            continue;
        }
        let message = MESSAGE.to_owned();
        match file.ast.enclosing_dotted_name(node) {
            Some(owner) => found.push_named(file, node, &owner, message),
            None => found.push(file, node, message),
        }
    }
}

fn is_cast(file: &FileContext<'_>, node: NodeId) -> bool {
    let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(node) else {
        return false;
    };
    if !file.semantic.may_name(file.ast, Place::file(*func), &CASTS) {
        return false;
    }
    let names = file.semantic.qualified_names(file.ast, Place::file(*func));
    names
        .iter()
        .any(|name| CASTS.iter().any(|cast| name.is(cast)))
}
