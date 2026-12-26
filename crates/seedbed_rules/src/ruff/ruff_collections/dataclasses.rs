use seedbed_python::{Expr, NodeId, NodeKind, Stmt};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::immutability::{self, Seen};
use crate::ruff::ruff_collections::classes::{self, AutoAttribs, Kind};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MUTABLE_DATACLASS_DEFAULT: Rule = Rule {
    name: "mutable-dataclass-default",
    summary: "a mutable default on a dataclass attribute",
    advice: "use field(default_factory=...)",
    origin: Origin::Ruff("RUF008"),
    exempt_roles: &[],
    check: Check::File(check_mutable),
};

pub(super) const FUNCTION_CALL_IN_DATACLASS_DEFAULT_ARGUMENT: Rule = Rule {
    name: "function-call-in-dataclass-default-argument",
    summary: "a call as the default of a dataclass attribute",
    advice: "use field(default_factory=...)",
    origin: Origin::Ruff("RUF009"),
    exempt_roles: &[],
    check: Check::File(check_calls),
};

struct Attribute {
    annotation: NodeId,
    value: NodeId,
}

fn attribute(file: &FileContext<'_>, statement: NodeId) -> Option<Attribute> {
    let NodeKind::Stmt(Stmt::AnnAssign {
        annotation,
        value: Some(value),
        ..
    }) = file.ast.kind(statement)
    else {
        return None;
    };
    Some(Attribute {
        annotation: *annotation,
        value: *value,
    })
}

fn check_mutable(file: &FileContext<'_>, found: &mut Diagnostics) {
    for class in classes::classes(file) {
        if classes::dataclass_kind(file, class).is_none() {
            continue;
        }
        for attribute in classes::body(file, class).filter_map(|next| attribute(file, next)) {
            if immutability::is_mutable_value(file, attribute.value)
                && !classes::is_class_var(file, attribute.annotation)
                && !immutability::is_immutable_annotation(
                    file,
                    attribute.annotation,
                    Seen::AtDefinition,
                )
            {
                let message = "a mutable default is shared by all instances".to_owned();
                found.push(file, attribute.value, message);
            }
        }
    }
}

fn check_calls(file: &FileContext<'_>, found: &mut Diagnostics) {
    for class in classes::classes(file) {
        if let Some((kind, _)) = classes::dataclass_kind(file, class) {
            check_class(file, (class, kind), found);
        }
    }
}

fn check_class(file: &FileContext<'_>, (class, kind): (NodeId, Kind), found: &mut Diagnostics) {
    let kind = match kind {
        Kind::Attrs(AutoAttribs::Unknown) => return,
        Kind::Attrs(AutoAttribs::Detected) => {
            let is_annotated = classes::body(file, class)
                .any(|next| matches!(file.ast.kind(next), NodeKind::Stmt(Stmt::AnnAssign { .. })));
            Kind::Attrs(if is_annotated {
                AutoAttribs::True
            } else {
                AutoAttribs::False
            })
        }
        Kind::Attrs(AutoAttribs::True | AutoAttribs::False) | Kind::Stdlib => kind,
    };
    for attribute in classes::body(file, class).filter_map(|next| attribute(file, next)) {
        let Some(call) = call_arguments::call(file.ast, attribute.value) else {
            continue;
        };
        let is_field = classes::is_dataclass_field(file, call.func, kind);
        if is_field || kind == Kind::Attrs(AutoAttribs::False) {
            continue;
        }
        if !is_allowed(file, class, &attribute, call.func) {
            found.push(file, attribute.value, message(file, call.func));
        }
    }
}

fn is_allowed(file: &FileContext<'_>, class: NodeId, attribute: &Attribute, func: NodeId) -> bool {
    immutability::is_immutable_annotation(file, attribute.annotation, Seen::AtDefinition)
        || classes::is_class_var(file, attribute.annotation)
        || immutability::is_immutable_callee(file, func, Seen::AtDefinition)
        || classes::is_descriptor(file, func)
        || (matches!(file.ast.kind(func), NodeKind::Expr(Expr::Name { .. }))
            && immutability::is_immutable_newtype_call(file, func, Seen::AtDefinition))
        || is_frozen_instance(file, class, func)
}

fn is_frozen_instance(file: &FileContext<'_>, class: NodeId, func: NodeId) -> bool {
    classes::class_scope(file, class)
        .and_then(|scope| classes::attribute_binding(file, func, scope))
        .and_then(|class| classes::dataclass_kind(file, class))
        .is_some_and(|(_, decorator)| classes::is_frozen(file, decorator))
}

fn message(file: &FileContext<'_>, func: NodeId) -> String {
    let is_dotted = matches!(
        file.ast.kind(func),
        NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
    );
    if is_dotted {
        let name = file.ast.text(file.ast.range(func));
        format!("do not call `{name}` in a dataclass default")
    } else {
        "do not call a function in a dataclass default".to_owned()
    }
}
