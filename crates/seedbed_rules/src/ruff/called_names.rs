use seedbed_python::{NodeId, NodeKind};
use seedbed_python_semantic::Place;

use crate::ruff::star_builtins;
use crate::run::FileContext;

pub(super) fn path(file: &FileContext<'_>, place: Place) -> Option<String> {
    let found = file.semantic.qualified_names(file.ast, place);
    let name = found.last()?;
    name.is(&name.path).then(|| name.path.clone())
}

pub(super) fn builtin_or_path(file: &FileContext<'_>, place: Place) -> Option<String> {
    if let Some(found) = path(file, place) {
        return Some(found);
    }
    let ast = file.semantic.tree(file.ast, place);
    let NodeKind::Expr(seedbed_python::Expr::Name { id, .. }) = ast.kind(place.node) else {
        return None;
    };
    star_builtins::is_unbound(file, place).then(|| format!("builtins.{}", ast.identifier(*id)))
}

pub(super) fn builtin(file: &FileContext<'_>, place: Place) -> Option<String> {
    let found = builtin_or_path(file, place)?;
    found.strip_prefix("builtins.").map(str::to_owned)
}

pub(super) fn is_any(file: &FileContext<'_>, node: NodeId, paths: &[&str]) -> bool {
    builtin_or_path(file, Place::file(node)).is_some_and(|found| paths.contains(&found.as_str()))
}
