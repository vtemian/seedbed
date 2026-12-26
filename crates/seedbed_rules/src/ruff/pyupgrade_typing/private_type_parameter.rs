use seedbed_python::{NodeKind, Stmt, TypeParam};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const PRIVATE_TYPE_PARAMETER: Rule = Rule {
    name: "private-type-parameter",
    summary: "a type parameter with a leading underscore",
    advice: "drop the underscore",
    origin: Origin::Ruff("UP049"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let parameters = [
        NodeType::TypeVar,
        NodeType::ParamSpec,
        NodeType::TypeVarTuple,
    ];
    for node in file.ast.of_kinds(&parameters) {
        let NodeKind::TypeParam(parameter) = file.ast.kind(node) else {
            continue;
        };
        let (TypeParam::TypeVar { name, .. }
        | TypeParam::ParamSpec { name, .. }
        | TypeParam::TypeVarTuple { name, .. }) = parameter;
        let written = &*file.ast.identifier(*name);
        if !written.starts_with('_') || written.ends_with('_') {
            continue;
        }
        let Some(owner) = file.ast.parent(node) else {
            continue;
        };
        let Some(kind) = owner_kind(file.ast.kind(owner)) else {
            continue;
        };
        let message = format!("generic {kind} uses private type parameters");
        found.push_range(&file.place, *name, message);
    }
}

fn owner_kind(owner: &NodeKind) -> Option<&'static str> {
    if matches!(owner, NodeKind::Stmt(Stmt::ClassDef { .. })) {
        return Some("class");
    }
    matches!(
        owner,
        NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. })
    )
    .then_some("function")
}
