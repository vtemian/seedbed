use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{Place, ScopeKind};

use crate::ruff::sites::Site;
use crate::ruff::{annotation_context, typing_places};
use crate::run::FileContext;

pub(super) fn is_seen(file: &FileContext<'_>, site: Site<'_>, module: &str) -> bool {
    is_seen_at(file, site.place(site.node), module)
}

pub(super) fn is_seen_at(file: &FileContext<'_>, place: Place, module: &str) -> bool {
    let start = typing_places::range(file, place).start;
    let is_deferred = place.quoted.is_some()
        || annotation_context::is_lazy_type_expression(file, place.node)
        || annotation_context::is_deferred_in_stub(file, place.node)
        || is_deferred(file, place.node);
    file.ast
        .of_kinds(&[NodeType::Import, NodeType::ImportFrom])
        .filter(|import| is_deferred || file.ast.range(*import).start < start)
        .any(|import| imports(file, import, module))
}

fn is_deferred(file: &FileContext<'_>, node: NodeId) -> bool {
    let mut next = file.semantic.scope_of(Place::file(node));
    while let Some(id) = next {
        let scope = file.semantic.scope(id);
        if matches!(
            scope.kind,
            ScopeKind::Function | ScopeKind::Lambda | ScopeKind::Annotation | ScopeKind::TypeAlias
        ) {
            return true;
        }
        next = scope.parent;
    }
    false
}

fn imports(file: &FileContext<'_>, import: NodeId, module: &str) -> bool {
    let ast = file.ast;
    let is_within = |path: &str| path.split('.').next() == Some(module);
    if let NodeKind::Stmt(Stmt::ImportFrom {
        module: Some(name),
        level,
        ..
    }) = ast.kind(import)
    {
        return level.unwrap_or_default() == 0 && is_within(&ast.identifier(*name));
    }
    matches!(ast.kind(import), NodeKind::Stmt(Stmt::Import { .. }))
        && ast.children(import).any(|alias| {
            matches!(ast.kind(alias), NodeKind::Alias(alias) if is_within(&ast.identifier(alias.name)))
        })
}
