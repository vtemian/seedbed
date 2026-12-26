use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};

use crate::diagnostic::Diagnostics;
use crate::ruff::immutability;
use crate::ruff::ruff_collections::classes;
use crate::ruff::seen_name::When;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MUTABLE_CLASS_DEFAULT: Rule = Rule {
    name: "mutable-class-default",
    summary: "a mutable default on a class attribute",
    advice: "initialize in __init__ or annotate with ClassVar",
    origin: Origin::Ruff("RUF012"),
    exempt_roles: &[],
    check: Check::File(check),
};

const SPECIAL: [&str; 4] = ["__slots__", "__dict__", "__weakref__", "__annotations__"];

enum Outcome {
    Passed,
    Reported(NodeId),
    Exempt,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for class in classes::classes(file) {
        check_class(file, class, found);
    }
}

fn check_class(file: &FileContext<'_>, class: NodeId, found: &mut Diagnostics) {
    let mut class_vars = HashSet::new();
    for statement in classes::body(file, class) {
        match outcome(file, (class, statement), &mut class_vars) {
            Outcome::Passed => {}
            Outcome::Exempt => return,
            Outcome::Reported(value) => {
                let message = "a mutable class attribute is shared by all instances".to_owned();
                found.push(file, value, message);
            }
        }
    }
}

fn outcome(
    file: &FileContext<'_>,
    (class, statement): (NodeId, NodeId),
    class_vars: &mut HashSet<String>,
) -> Outcome {
    let when = When::End;
    let kind = file.ast.kind(statement);
    if let NodeKind::Stmt(Stmt::AnnAssign {
        target,
        annotation,
        value: Some(value),
        ..
    }) = kind
    {
        let name = name_of(file, *target);
        let is_class_var = classes::is_class_var(file, (*annotation, when));
        if is_class_var {
            class_vars.extend(name.clone());
        }
        if is_special(name.as_deref())
            || is_class_var
            || !immutability::is_mutable_value(file, *value, when)
            || classes::is_typing_member(file, (*annotation, when), "Final")
            || immutability::is_immutable_annotation(file, *annotation, when)
            || classes::dataclass_kind(file, class).is_some()
        {
            return Outcome::Passed;
        }
        return reported(file, class, *value);
    }
    let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = kind else {
        return Outcome::Passed;
    };
    let targets = file.ast.list(*targets);
    let is_allowed = targets.iter().all(|target| {
        let name = name_of(file, *target);
        is_special(name.as_deref()) || name.is_some_and(|name| class_vars.contains(&name))
    });
    if is_allowed || !immutability::is_mutable_value(file, *value, when) {
        return Outcome::Passed;
    }
    let is_fields = targets
        .first()
        .and_then(|target| name_of(file, *target))
        .is_some_and(|name| name == "_fields_");
    if is_fields && classes::is_structure(file, class) {
        return Outcome::Exempt;
    }
    reported(file, class, *value)
}

fn reported(file: &FileContext<'_>, class: NodeId, value: NodeId) -> Outcome {
    if classes::copies_defaults(file, class) {
        Outcome::Exempt
    } else {
        Outcome::Reported(value)
    }
}

fn name_of(file: &FileContext<'_>, target: NodeId) -> Option<String> {
    let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(target) else {
        return None;
    };
    Some(file.ast.identifier(*id).into_owned())
}

fn is_special(name: Option<&str>) -> bool {
    name.is_some_and(|name| SPECIAL.contains(&name))
}
