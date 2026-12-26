use seedbed_python::{Expr, NodeKind};
use seedbed_python_semantic::{Place, Target};

use crate::ruff::{seen_module, seen_name, typing_places};
use crate::run::FileContext;

const BUILTINS: &str = "builtins";

pub(super) fn is_builtin_named(file: &FileContext<'_>, place: Place, member: &str) -> bool {
    is_builtin_named_from(file, (place, place), member)
}

pub(super) fn is_builtin_named_from(
    file: &FileContext<'_>,
    (place, from): (Place, Place),
    member: &str,
) -> bool {
    let ast = typing_places::tree(file, place);
    let kind = ast.kind(place.node);
    let may_be = if let NodeKind::Expr(Expr::Attribute { attr, .. }) = kind {
        ast.identifier(*attr) == member
    } else if let NodeKind::Expr(Expr::Name { id, .. }) = kind {
        let written = &*ast.identifier(*id);
        written == member || file.semantic.imports_member(written, &[BUILTINS], member)
    } else {
        false
    };
    if !may_be {
        return false;
    }
    if matches!(kind, NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == member)
        && !seen_module::is_seen_at(file, from, BUILTINS)
    {
        return seen_name::target(file, from, member) == Target::Builtin;
    }
    seen_name::qualified_name_from(file, place, Some(from)).is_some_and(|name| {
        let found = name.path.strip_prefix("builtins.");
        found == Some(member) && name.is(&name.path)
    })
}
