use seedbed_python::NodeId;

use crate::ruff::sites::Site;
use crate::ruff::star_builtins;
use crate::run::FileContext;

pub(super) fn builtin_among(
    file: &FileContext<'_>,
    site: Site<'_>,
    node: NodeId,
    paths: &[&str],
) -> bool {
    let name = match site.quoted {
        Some(_) => site.name(file, node),
        None => star_builtins::qualified_name(file, node),
    };
    name.is_some_and(|name| paths.iter().any(|path| name.is(path)))
}
