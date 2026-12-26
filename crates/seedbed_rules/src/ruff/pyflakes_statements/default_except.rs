use seedbed_python::{ExceptHandler, NodeKind, Stmt};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const DEFAULT_EXCEPT_NOT_LAST: Rule = Rule {
    name: "default-except-not-last",
    summary: "a bare except before another handler",
    advice: "move the bare except to the end",
    origin: Origin::Ruff("F707"),
    exempt_roles: &[],
    check: Check::File(check_default_except_not_last),
};

fn check_default_except_not_last(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::Try) {
        let NodeKind::Stmt(Stmt::Try { handlers, .. }) = file.ast.kind(node) else {
            continue;
        };
        let Some((_, earlier)) = file.ast.list(*handlers).split_last() else {
            continue;
        };
        for handler in earlier {
            if matches!(
                file.ast.kind(*handler),
                NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { type_: None, .. })
            ) {
                let message = "bare except must be the last handler";
                found.push(file, *handler, message.to_owned());
            }
        }
    }
}
