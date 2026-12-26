use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_semantic::Place;

use crate::ruff::seen_name;
use crate::ruff::type_checking;
use crate::run::FileContext;

pub(super) fn is_version_or_type_checking_test(file: &FileContext<'_>, test: NodeId) -> bool {
    type_checking::is_test(file, test) || mentions_version(file, test)
}

fn mentions_version(file: &FileContext<'_>, test: NodeId) -> bool {
    let mut waiting = vec![test];
    while let Some(node) = waiting.pop() {
        let is_named = matches!(
            file.ast.kind(node),
            NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
        );
        if is_named && names(file, node, &["sys.version_info", "sys.platform"]) {
            return true;
        }
        waiting.extend(file.ast.children(node));
    }
    false
}

fn names(file: &FileContext<'_>, node: NodeId, paths: &[&str]) -> bool {
    seen_name::qualified_name(file, Place::file(node))
        .is_some_and(|name| paths.iter().any(|path| name.is(path)))
}
