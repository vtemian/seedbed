use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_semantic::{BindingId, Runs, ScopeId, Symbol};

use crate::ruff::sites::Site;
use crate::run::FileContext;

pub(super) fn binding_of<'file>(
    file: &FileContext<'file>,
    site: Site<'file>,
    name: NodeId,
) -> Option<(&'file Symbol, BindingId)> {
    let NodeKind::Expr(Expr::Name { id, .. }) = site.ast.kind(name) else {
        return None;
    };
    let written = site.ast.identifier(*id);
    let semantic = file.semantic;
    let mut scope = semantic.scope_of(site.place(name));
    while let Some(current) = scope {
        let symbol = semantic
            .symbol_named(current, &written)
            .map(|symbol| semantic.symbol(symbol));
        if let Some(symbol) = symbol
            && let Some(found) = binding_at(file, site, (symbol, name))
        {
            return Some((symbol, found));
        }
        scope = semantic.scope(current).parent;
    }
    let symbol = semantic
        .symbol_named(semantic.module_scope(), &written)
        .map(|symbol| semantic.symbol(symbol))?;
    binding_at(file, site, (symbol, name)).map(|found| (symbol, found))
}

fn binding_at(
    file: &FileContext<'_>,
    site: Site<'_>,
    (symbol, name): (&Symbol, NodeId),
) -> Option<BindingId> {
    let quoted = site.place(name).quoted;
    symbol.bindings.iter().copied().find(|id| {
        let place = file.semantic.binding(*id).place;
        place.node.0 == name.0 && place.quoted == quoted
    })
}

pub(super) fn runs_later(file: &FileContext<'_>, from: ScopeId, to: ScopeId) -> bool {
    let mut current = Some(from);
    while let Some(scope) = current {
        if scope == to {
            return false;
        }
        let found = file.semantic.scope(scope);
        if found.kind.runs() == Runs::Later {
            return true;
        }
        current = found.parent;
    }
    false
}
