use seedbed_python::{CmpOperator, Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::typed_bindings::{self, Wanted};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const IF_KEY_IN_DICT_DEL: Rule = Rule {
    name: "if-key-in-dict-del",
    summary: "a key tested with in and then deleted",
    advice: "use dict.pop(key, None)",
    origin: Origin::Ruff("RUF051"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::If) {
        let Some((delete, dict)) = guarded_delete(file.ast, node) else {
            continue;
        };
        let is_dict = typed_bindings::only_names(file, Place::file(dict), Wanted::Dict);
        if is_dict {
            let message = "use `pop` instead of `key in dict` followed by `del dict[key]`";
            found.push(file, delete, message.to_owned());
        }
    }
}

fn guarded_delete(ast: &Ast, node: NodeId) -> Option<(NodeId, NodeId)> {
    let NodeKind::Stmt(Stmt::If { test, body, orelse }) = ast.kind(node) else {
        return None;
    };
    let [delete] = ast.list(*body) else {
        return None;
    };
    let NodeKind::Stmt(Stmt::Delete { targets }) = ast.kind(*delete) else {
        return None;
    };
    let [deleted] = ast.list(*targets) else {
        return None;
    };
    let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = ast.kind(*deleted) else {
        return None;
    };
    let NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    }) = ast.kind(*test)
    else {
        return None;
    };
    let ([CmpOperator::In], [dict]) = (ast.operators(*ops), ast.list(*comparators)) else {
        return None;
    };
    let is_same = same_name(ast, *dict, *value) && same_key(ast, *left, *slice);
    let is_elif = ast.text(ast.range(node)).starts_with("elif");
    (orelse.len == 0 && !is_elif && is_same).then_some((*delete, *dict))
}

fn same_name(ast: &Ast, left: NodeId, right: NodeId) -> bool {
    let (NodeKind::Expr(Expr::Name { id: left, .. }), NodeKind::Expr(Expr::Name { id: right, .. })) =
        (ast.kind(left), ast.kind(right))
    else {
        return false;
    };
    ast.identifier(*left) == ast.identifier(*right)
}

fn same_key(ast: &Ast, tested: NodeId, deleted: NodeId) -> bool {
    same_name(ast, tested, deleted)
        || ast
            .constant(tested)
            .is_some_and(|tested| Some(tested) == ast.constant(deleted))
}
