use seedbed_python::{ExceptHandler, NodeKind, Stmt, TextRange};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const BARE_EXCEPT: Rule = Rule {
    name: "bare-except",
    summary: "an except clause that names no exception",
    advice: "name the exception",
    origin: Origin::Ruff("E722"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for handler in file.ast.of_kind(NodeType::ExceptHandler) {
        let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler {
            type_: None, body, ..
        }) = file.ast.kind(handler)
        else {
            continue;
        };
        let mut body = file.ast.list(*body).iter();
        let reraises = body.any(|statement| {
            matches!(
                file.ast.kind(*statement),
                NodeKind::Stmt(Stmt::Raise { exc: None, .. })
            )
        });
        if !reraises {
            let start = file.ast.range(handler).start;
            let range = TextRange {
                start,
                end: start + "except".len(),
            };
            let message = "do not use bare `except`".to_owned();
            found.push_range(&file.place, range, message);
        }
    }
}
