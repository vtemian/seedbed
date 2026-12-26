use seedbed_python::{ExceptHandler, Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Resolution;

use crate::ruff::sites::{self, Site};
use crate::ruff::star_builtins;
use crate::run::FileContext;

pub(super) fn walk(ast: &Ast, roots: &[NodeId], mut visit: impl FnMut(NodeId) -> bool) {
    let mut waiting: Vec<NodeId> = roots.iter().rev().copied().collect();
    while let Some(node) = waiting.pop() {
        let is_statement = matches!(ast.kind(node), NodeKind::Stmt(_));
        if is_statement && !visit(node) {
            continue;
        }
        let first = waiting.len();
        waiting.extend(nested(ast, node));
        waiting[first..].reverse();
    }
}

pub(super) fn nested(ast: &Ast, node: NodeId) -> impl Iterator<Item = NodeId> + '_ {
    ast.children(node).filter(|child| {
        matches!(
            ast.kind(*child),
            NodeKind::Stmt(_) | NodeKind::ExceptHandler(_) | NodeKind::MatchCase(_)
        )
    })
}

pub(super) fn is_definition(kind: &NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Stmt(
            Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. } | Stmt::ClassDef { .. }
        )
    )
}

pub(super) fn is_try(kind: &NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Stmt(Stmt::Try { .. } | Stmt::TryStar { .. })
    )
}

#[derive(Clone, Copy)]
pub(super) struct Try<'ast> {
    pub(super) body: &'ast [NodeId],
    pub(super) handlers: &'ast [NodeId],
    pub(super) orelse: &'ast [NodeId],
    pub(super) finalbody: &'ast [NodeId],
}

pub(super) fn try_parts(ast: &Ast, node: NodeId) -> Option<Try<'_>> {
    let NodeKind::Stmt(
        Stmt::Try {
            body,
            handlers,
            orelse,
            finalbody,
        }
        | Stmt::TryStar {
            body,
            handlers,
            orelse,
            finalbody,
        },
    ) = ast.kind(node)
    else {
        return None;
    };
    Some(Try {
        body: ast.list(*body),
        handlers: ast.list(*handlers),
        orelse: ast.list(*orelse),
        finalbody: ast.list(*finalbody),
    })
}

#[derive(Clone, Copy)]
pub(super) struct Handler<'ast> {
    pub(super) caught: Option<NodeId>,
    pub(super) name: Option<seedbed_python::TextRange>,
    pub(super) body: &'ast [NodeId],
}

pub(super) fn handler_parts(ast: &Ast, node: NodeId) -> Option<Handler<'_>> {
    let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { type_, name, body }) =
        ast.kind(node)
    else {
        return None;
    };
    Some(Handler {
        caught: *type_,
        name: *name,
        body: ast.list(*body),
    })
}

pub(super) fn tries<'file>(
    file: &FileContext<'file>,
) -> impl Iterator<Item = (Site<'file>, Try<'file>)> {
    sites::of_kind(file, NodeType::Try)
        .chain(sites::of_kind(file, NodeType::TryStar))
        .filter_map(|site| try_parts(site.ast, site.node).map(|parts| (site, parts)))
}

pub(super) fn callable(ast: &Ast, node: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(node) {
        return *func;
    }
    node
}

pub(super) fn is_builtin(
    file: &FileContext<'_>,
    site: Site<'_>,
    node: NodeId,
    names: &[&str],
) -> bool {
    if !matches!(
        site.ast.kind(node),
        NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
    ) {
        return false;
    }
    let resolved = site.name(file, node).is_some_and(|name| {
        let found = name.path.strip_prefix("builtins.");
        found.is_some_and(|found| names.contains(&found) && name.is(&name.path))
    });
    resolved
        || names
            .iter()
            .any(|name| star_builtins::is_builtin(file, site, node, name))
}

pub(super) fn is_bare_builtin(
    file: &FileContext<'_>,
    site: Site<'_>,
    node: NodeId,
    names: &[&str],
) -> bool {
    let NodeKind::Expr(Expr::Name { id, .. }) = site.ast.kind(node) else {
        return false;
    };
    let written = site.ast.identifier(*id);
    let is_imported = file
        .semantic
        .reference_at(site.place(node))
        .is_some_and(|reference| {
            matches!(
                file.semantic.reference(reference).resolution,
                Resolution::Symbol(_)
            )
        });
    names.contains(&&*written) && !is_imported && is_builtin(file, site, node, names)
}
