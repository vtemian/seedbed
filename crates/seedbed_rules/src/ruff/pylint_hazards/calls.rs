use seedbed_python::NodeId;
use seedbed_python_ast::NodeType;

use crate::ruff::call_arguments;
use crate::ruff::seen_name;
use crate::ruff::trees::{self, Tree};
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
    seen_name::is_any(file, tree.place(node), paths)
}

pub(super) fn calls_imported(
    file: &FileContext<'_>,
    tree: Tree<'_>,
    call: NodeId,
    paths: &[&str],
) -> bool {
    path(file, tree, call).is_some_and(|path| paths.contains(&path.as_str()))
}

pub(super) fn path(file: &FileContext<'_>, tree: Tree<'_>, call: NodeId) -> Option<String> {
    let func = call_arguments::call(tree.ast, call)?.func;
    seen_name::qualified_name(file, tree.place(func)).map(|name| name.path)
}
