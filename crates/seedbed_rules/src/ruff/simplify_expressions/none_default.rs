use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::simplify_expressions::shared;
use crate::ruff::trees::Tree;
use crate::ruff::typed_bindings::{self, Wanted};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const DICT_GET_WITH_NONE_DEFAULT: Rule = Rule {
    name: "dict-get-with-none-default",
    summary: "dict.get with None as the default",
    advice: "drop the default",
    origin: Origin::Ruff("SIM910"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (tree, node) in shared::of_kind(file, NodeType::Call) {
        if is_redundant(file, tree, node) {
            let message = "drop the `None` default of `dict.get`";
            found.push_range(&file.place, tree.range(node), message.to_owned());
        }
    }
}

fn is_redundant(file: &FileContext<'_>, tree: Tree<'_>, call: NodeId) -> bool {
    let ast = tree.ast;
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(call)
    else {
        return false;
    };
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(*func) else {
        return false;
    };
    let is_none_default = ast
        .list(*args)
        .get(1)
        .is_some_and(|default| matches!(shared::literal(ast, *default), Some(LiteralKind::None)));
    if keywords.len != 0 || !is_none_default || &*ast.identifier(*attr) != "get" {
        return false;
    }
    let NodeKind::Expr(expression) = ast.kind(*value) else {
        return false;
    };
    if let Expr::Name { .. } = expression {
        return typed_bindings::names(file, tree.place(*value), Wanted::Dict);
    }
    matches!(expression, Expr::Dict { .. } | Expr::DictComp { .. })
}
