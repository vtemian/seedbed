use seedbed_python::NodeId;
use seedbed_python_semantic::{Place, Root};

use crate::run::FileContext;

pub(super) fn names(file: &FileContext<'_>, expression: NodeId, path: &str) -> bool {
    let candidates = file
        .semantic
        .qualified_names(file.ast, Place::file(expression));
    let Some(name) = candidates.last() else {
        return false;
    };
    match name.root {
        Root::Absolute => name.path == path,
        Root::Local => file.module.is_some_and(|module| {
            path.strip_prefix(module.name.as_str())
                .and_then(|rest| rest.strip_prefix('.'))
                == Some(name.path.as_str())
        }),
        Root::Relative(_) => false,
    }
}
