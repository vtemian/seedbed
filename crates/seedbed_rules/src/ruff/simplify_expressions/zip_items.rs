use std::borrow::Cow;

use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::simplify_expressions::shared;
use crate::ruff::trees::Tree;
use crate::ruff::typed_bindings::{self, Wanted};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ZIP_DICT_KEYS_AND_VALUES: Rule = Rule {
    name: "zip-dict-keys-and-values",
    summary: "zip of the keys and values of one dict",
    advice: "use dict.items",
    origin: Origin::Ruff("SIM911"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (tree, node) in shared::of_kind(file, NodeType::Call) {
        if is_items(file, tree, node) {
            let message = "use `.items()` instead of zipping `.keys()` and `.values()`";
            found.push_range(&file.place, tree.range(node), message.to_owned());
        }
    }
}

fn is_items(file: &FileContext<'_>, tree: Tree<'_>, call: NodeId) -> bool {
    let ast = tree.ast;
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(call)
    else {
        return false;
    };
    let is_strict_or_none = match ast.list(*keywords) {
        [] => true,
        [only] => matches!(
            ast.kind(*only),
            NodeKind::Keyword(keyword)
                if keyword.arg.is_some_and(|arg| &*ast.identifier(arg) == "strict")
        ),
        _ => false,
    };
    let [first, second] = ast.list(*args) else {
        return false;
    };
    let (Some((keyed, keys)), Some((other, values))) =
        (method_of_name(ast, *first), method_of_name(ast, *second))
    else {
        return false;
    };
    is_strict_or_none
        && keys == "keys"
        && values == "values"
        && shared::name(ast, keyed) == shared::name(ast, other)
        && shared::names_builtin(file, tree.place(*func), "zip")
        && typed_bindings::names(file, tree.place(keyed), Wanted::Dict)
}

fn method_of_name(ast: &Ast, call: NodeId) -> Option<(NodeId, Cow<'_, str>)> {
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(call)
    else {
        return None;
    };
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(*func) else {
        return None;
    };
    let is_bare = args.len == 0 && keywords.len == 0;
    let is_name = matches!(ast.kind(*value), NodeKind::Expr(Expr::Name { .. }));
    (is_bare && is_name).then(|| (*value, ast.identifier(*attr)))
}
