use seedbed_python::{Expr, NodeKind};
use seedbed_python_semantic::{Place, QualifiedName, Target};

use crate::ruff::seen_name::{self, When};
use crate::ruff::{seen_module, typing_places};
use crate::run::FileContext;

const BUILTINS: &str = "builtins";

pub(super) fn is_builtin_named(file: &FileContext<'_>, place: Place, member: &str) -> bool {
    is_builtin_when(file, (place, When::Read), member)
}

pub(super) fn builtin_among<'name>(
    file: &FileContext<'_>,
    place: Place,
    members: &[&'name str],
) -> Option<&'name str> {
    let mut members = members.iter().copied();
    members.find(|member| is_builtin_named(file, place, member))
}

pub(super) fn is_builtin_when(
    file: &FileContext<'_>,
    (place, when): (Place, When),
    member: &str,
) -> bool {
    match spelling(file, place, member) {
        Spelling::Other => false,
        Spelling::Plain if !seen_module::is_seen_when(file, (place, when), BUILTINS) => {
            seen_name::target_when(file, (place, when), member) == Target::Builtin
        }
        Spelling::Plain | Spelling::Imported => seen_name::qualified_name_when(file, place, when)
            .is_some_and(|name| builtin_member(&name) == Some(member)),
    }
}

pub(super) fn builtin_member(name: &QualifiedName) -> Option<&str> {
    let (module, member) = name.path.split_once('.')?;
    (module.is_empty() || module == BUILTINS).then_some(member)
}

enum Spelling {
    Plain,
    Imported,
    Other,
}

fn spelling(file: &FileContext<'_>, place: Place, member: &str) -> Spelling {
    let ast = typing_places::tree(file, place);
    let kind = ast.kind(place.node);
    if let NodeKind::Expr(Expr::Attribute { attr, .. }) = kind
        && ast.identifier(*attr) == member
    {
        return Spelling::Imported;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = kind else {
        return Spelling::Other;
    };
    let written = &*ast.identifier(*id);
    if written == member {
        Spelling::Plain
    } else if file.semantic.imports_member(written, &[BUILTINS], member) {
        Spelling::Imported
    } else {
        Spelling::Other
    }
}
