use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::{call_arguments, constant_values, sites, target_version};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ACCESS_ANNOTATIONS_FROM_CLASS_DICT: Rule = Rule {
    name: "access-annotations-from-class-dict",
    summary: "__annotations__ read from __dict__",
    advice: "use annotationlib.get_annotations or inspect.get_annotations",
    origin: Origin::Ruff("RUF063"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 10) {
        return;
    }
    let message = if target_version::targets(file, 14) {
        "use annotationlib.get_annotations instead of __dict__ access"
    } else {
        "use inspect.get_annotations instead of __dict__ access"
    };
    for site in sites::of_kind(file, NodeType::Call) {
        if is_get_of_annotations(site.ast, site.node) {
            found.push_range(&file.place, site.range(site.node), message.to_owned());
        }
    }
    for site in sites::of_kind(file, NodeType::Subscript) {
        if is_key_of_annotations(site.ast, site.node) {
            found.push_range(&file.place, site.range(site.node), message.to_owned());
        }
    }
}

fn is_get_of_annotations(ast: &Ast, node: NodeId) -> bool {
    let Some(call) = call_arguments::call(ast, node) else {
        return false;
    };
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(call.func) else {
        return false;
    };
    ast.identifier(*attr) == "get"
        && is_class_dict(ast, *value)
        && call.keywords.is_empty()
        && call.args.len() <= 2
        && call
            .positional(0)
            .is_some_and(|key| is_annotations_text(ast, key))
}

fn is_key_of_annotations(ast: &Ast, node: NodeId) -> bool {
    let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = ast.kind(node) else {
        return false;
    };
    is_annotations_text(ast, *slice) && is_class_dict(ast, *value)
}

fn is_class_dict(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Attribute { attr, .. }) if ast.identifier(*attr) == "__dict__"
    )
}

fn is_annotations_text(ast: &Ast, node: NodeId) -> bool {
    constant_values::text(ast, node).is_some_and(|text| text == "__annotations__")
}
