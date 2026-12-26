use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::Ast;
use seedbed_python_semantic::{Place, Target};

use crate::ruff::resolved_names;
use crate::ruff::seen_name;
use crate::ruff::sites::Site;
use crate::run::FileContext;

pub(super) struct Call<'file> {
    pub(super) func: NodeId,
    pub(super) args: &'file [NodeId],
    pub(super) keywords: &'file [NodeId],
}

pub(super) fn call(ast: &Ast, node: NodeId) -> Option<Call<'_>> {
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(node)
    else {
        return None;
    };
    Some(Call {
        func: *func,
        args: ast.list(*args),
        keywords: ast.list(*keywords),
    })
}

pub(super) fn is_written(ast: &Ast, node: NodeId, name: &str) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == name)
}

pub(super) fn lone_argument(ast: &Ast, call: &Call<'_>, name: &str) -> Option<NodeId> {
    let [argument] = call.args else {
        return None;
    };
    (call.keywords.is_empty() && is_written(ast, call.func, name)).then_some(*argument)
}

pub(super) fn first_argument(ast: &Ast, call: &Call<'_>, name: &str) -> Option<NodeId> {
    let is_short = call.keywords.is_empty() && call.args.len() <= 1;
    let first = call.args.first().copied()?;
    (is_short && is_written(ast, call.func, name)).then_some(first)
}

pub(super) fn builtin_called(
    file: &FileContext<'_>,
    site: Site<'_>,
    func: NodeId,
    wanted: &[&'static str],
) -> Option<&'static str> {
    resolved_names::builtin_among(file, site.place(func), wanted)
}

pub(in crate::ruff) fn builtin_is_visible(
    file: &FileContext<'_>,
    site: Site<'_>,
    node: NodeId,
    name: &str,
) -> bool {
    is_visible_at(file, site.place(node), name)
}

pub(in crate::ruff) fn is_visible_at(file: &FileContext<'_>, place: Place, name: &str) -> bool {
    seen_name::target(file, place, name) == Target::Builtin
}

pub(super) fn any_within(ast: &Ast, root: NodeId, mut wanted: impl FnMut(NodeId) -> bool) -> bool {
    let mut waiting = vec![root];
    while let Some(node) = waiting.pop() {
        if wanted(node) {
            return true;
        }
        waiting.extend(ast.children(node));
    }
    false
}
