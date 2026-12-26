use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Place;

use super::shared;
use crate::diagnostic::Diagnostics;
use crate::ruff::identifiers;
use crate::ruff::resolved_names;
use crate::ruff::sites;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const GET_ATTR_WITH_CONSTANT: Rule = Rule {
    name: "get-attr-with-constant",
    summary: "getattr with a constant attribute name",
    advice: "read the attribute with a dot",
    origin: Origin::Ruff("B009"),
    exempt_roles: &[],
    check: Check::File(check_get),
};

pub(super) const SET_ATTR_WITH_CONSTANT: Rule = Rule {
    name: "set-attr-with-constant",
    summary: "setattr with a constant attribute name",
    advice: "assign to the attribute with a dot",
    origin: Origin::Ruff("B010"),
    exempt_roles: &[],
    check: Check::File(check_set),
};

fn check_get(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some((func, [object, name], [])) = shared::call_parts(site.ast, site.node) else {
            continue;
        };
        if constant_name(site.ast, (*object, *name)).is_some()
            && resolved_names::is_builtin_named(file, site.place(func), "getattr")
        {
            let message = "do not call `getattr` with a constant attribute value; it is not any \
                           safer than normal property access";
            found.push_range(&file.place, site.range(site.node), message.to_owned());
        }
    }
}

fn check_set(file: &FileContext<'_>, found: &mut Diagnostics) {
    for call in file.ast.of_kind(NodeType::Call) {
        let Some((func, [object, name, _], [])) = shared::call_parts(file.ast, call) else {
            continue;
        };
        let is_statement = file.ast.parent(call).is_some_and(|parent| {
            matches!(file.ast.kind(parent), NodeKind::Stmt(Stmt::Expr { .. }))
        });
        if is_statement
            && constant_name(file.ast, (*object, *name)).is_some_and(|name| name != "__debug__")
            && resolved_names::is_builtin_named(file, Place::file(func), "setattr")
        {
            let message = "do not call `setattr` with a constant attribute value; it is not any \
                           safer than normal property access";
            found.push(file, call, message.to_owned());
        }
    }
}

fn constant_name(ast: &Ast, (object, name): (NodeId, NodeId)) -> Option<String> {
    if matches!(ast.kind(object), NodeKind::Expr(Expr::Starred { .. })) {
        return None;
    }
    let name = shared::text(ast, name)?;
    let is_mangled = name.starts_with("__") && !name.ends_with("__");
    (!is_mangled && identifiers::is_identifier(&name)).then(|| name.into_owned())
}
