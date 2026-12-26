use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::class_bases;
use crate::ruff::decorators;
use crate::ruff::seen_name::{self, When};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const ATTRS: &[&str] = &[
    "attrs.define",
    "attrs.frozen",
    "attrs.mutable",
    "attr.define",
    "attr.frozen",
    "attr.mutable",
    "attr.s",
    "attr.attributes",
    "attr.attrs",
];

pub(super) const DATACLASS_ENUM: Rule = Rule {
    name: "dataclass-enum",
    summary: "an enum decorated with @dataclass",
    advice: "remove @dataclass or the Enum base",
    origin: Origin::Ruff("RUF049"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for class in file.ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef {
            bases,
            decorator_list,
            ..
        }) = file.ast.kind(class)
        else {
            continue;
        };
        if bases.len == 0 {
            continue;
        }
        let decorators = file.ast.list(*decorator_list);
        let Some(decorator) = stdlib_dataclass(file, decorators) else {
            continue;
        };
        if class_bases::is_enumeration(file, class, When::After(class)) {
            let message = "an enum class should not be decorated with `@dataclass`";
            found.push_range(
                &file.place,
                decorators::with_at(file, decorator),
                message.to_owned(),
            );
        }
    }
}

fn stdlib_dataclass(file: &FileContext<'_>, decorators: &[NodeId]) -> Option<NodeId> {
    for decorator in decorators {
        let called = unwrapped_call(file, *decorator);
        let Some(name) = seen_name::qualified_name(file, Place::file(called)) else {
            continue;
        };
        if name.is("dataclasses.dataclass") {
            return Some(*decorator);
        }
        if ATTRS.iter().any(|path| name.is(path)) {
            return None;
        }
    }
    None
}

fn unwrapped_call(file: &FileContext<'_>, node: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(node) {
        *func
    } else {
        node
    }
}
