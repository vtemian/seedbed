use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::Ast;
use seedbed_python_semantic::{Binding, Place, Root, Target};

use crate::ruff::seen_name;
use crate::ruff::sites::Site;
use crate::ruff::star_builtins;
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
    wanted: &'static [&'static str],
) -> Option<&'static str> {
    let may_match = match site.ast.kind(func) {
        NodeKind::Expr(Expr::Name { .. }) => true,
        NodeKind::Expr(Expr::Attribute { attr, .. }) => {
            let attribute = site.ast.identifier(*attr);
            wanted.iter().any(|name| *name == attribute)
        }
        NodeKind::Expr(_)
        | NodeKind::Mod(_)
        | NodeKind::Stmt(_)
        | NodeKind::Comprehension(_)
        | NodeKind::ExceptHandler(_)
        | NodeKind::Arguments(_)
        | NodeKind::Arg(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::MatchCase(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_) => false,
    };
    if !may_match {
        return None;
    }
    if let Some(found) = wanted
        .iter()
        .copied()
        .find(|name| is_written(site.ast, func, name))
        && builtin_is_visible(file, site, func, found)
    {
        return Some(found);
    }
    let name = star_builtins::name_at(file, site, func)?;
    if name.root != Root::Absolute {
        return None;
    }
    let member = name.path.strip_prefix("builtins.")?;
    wanted.iter().copied().find(|wanted| *wanted == member)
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

pub(in crate::ruff) fn shadowing_binding<'model>(
    file: &FileContext<'model>,
    place: Place,
    name: &str,
) -> Option<&'model Binding> {
    let Target::Binding(id) = seen_name::target(file, place, name) else {
        return None;
    };
    Some(file.semantic.binding(id))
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
