use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{QualifiedName, Root};

use crate::ruff::trees::{self, Tree};
use crate::ruff::{call_arguments, called, star_builtins};
use crate::run::FileContext;

pub(super) fn calls<'file>(
    file: &FileContext<'file>,
) -> impl Iterator<Item = (Tree<'file>, NodeId)> {
    trees::with_quoted(file).flat_map(|tree| {
        tree.ast
            .of_kind(NodeType::Call)
            .map(move |call| (tree, call))
    })
}

pub(super) fn imported_is(
    file: &FileContext<'_>,
    tree: Tree<'_>,
    node: NodeId,
    paths: &[&str],
) -> bool {
    file.semantic.may_name(file.ast, tree.place(node), paths)
        && last_name(file, tree, node).is_some_and(|name| paths.iter().any(|path| name.is(path)))
}

fn last_name(file: &FileContext<'_>, tree: Tree<'_>, node: NodeId) -> Option<QualifiedName> {
    let place = tree.place(node);
    let only = file.semantic.qualified_name(file.ast, place);
    only.or_else(|| file.semantic.qualified_names(file.ast, place).pop())
}

pub(super) fn calls_imported(
    file: &FileContext<'_>,
    tree: Tree<'_>,
    call: NodeId,
    paths: &[&str],
) -> bool {
    if tree.place(call).quoted.is_none()
        && let Some(name) = file.semantic.callee(file.ast, call)
    {
        return paths.iter().any(|path| name.is(path));
    }
    call_arguments::call(tree.ast, call)
        .is_some_and(|read| imported_is(file, tree, read.func, paths))
}

pub(super) fn path(file: &FileContext<'_>, tree: Tree<'_>, call: NodeId) -> Option<String> {
    let is_written = tree.place(call).quoted.is_none();
    if is_written && let Some(path) = called::path(file, call) {
        return Some(path);
    }
    let func = call_arguments::call(tree.ast, call)?.func;
    match last_name(file, tree, func) {
        Some(name) if name.root == Root::Absolute => Some(name.path),
        Some(_) => None,
        None => builtin_behind_star(file, tree, func),
    }
}

fn builtin_behind_star(file: &FileContext<'_>, tree: Tree<'_>, func: NodeId) -> Option<String> {
    let NodeKind::Expr(Expr::Name { id, .. }) = tree.ast.kind(func) else {
        return None;
    };
    star_builtins::is_unbound(file, tree.place(func))
        .then(|| format!("builtins.{}", tree.ast.identifier(*id)))
}
