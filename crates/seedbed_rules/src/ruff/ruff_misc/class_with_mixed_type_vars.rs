use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::seen_name;
use crate::ruff::target_version;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const GENERIC: &[&str] = &[
    "typing.Generic",
    "typing_extensions.Generic",
    "_typeshed.Generic",
];

pub(super) const CLASS_WITH_MIXED_TYPE_VARS: Rule = Rule {
    name: "class-with-mixed-type-vars",
    summary: "a class with type parameters that also inherits from Generic",
    advice: "move the type variables into the parameter list and drop Generic",
    origin: Origin::Ruff("RUF053"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 12) {
        return;
    }
    for class in file.ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef {
            type_params, bases, ..
        }) = file.ast.kind(class)
        else {
            continue;
        };
        if type_params.len == 0 {
            continue;
        }
        let generic = file
            .ast
            .list(*bases)
            .iter()
            .find(|base| is_generic(file, **base));
        if let Some(base) = generic {
            let message = "class with type parameter list inherits from `Generic`";
            found.push(file, *base, message.to_owned());
        }
    }
}

fn is_generic(file: &FileContext<'_>, base: NodeId) -> bool {
    let NodeKind::Expr(Expr::Subscript { value, .. }) = file.ast.kind(base) else {
        return false;
    };
    seen_name::qualified_name(file, Place::file(*value))
        .is_some_and(|name| GENERIC.iter().any(|path| name.is(path)))
}
