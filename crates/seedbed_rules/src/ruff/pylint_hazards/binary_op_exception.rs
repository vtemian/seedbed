use seedbed_python::{BoolOperator, ExceptHandler, Expr, NodeKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;
pub(super) const BINARY_OP_EXCEPTION: Rule = Rule {
    name: "binary-op-exception",
    summary: "an except clause catching the result of and or or",
    advice: "list the exceptions in a tuple",
    origin: Origin::Ruff("PLW0711"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for handler in file.ast.of_kind(NodeType::ExceptHandler) {
        let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { type_, .. }) =
            file.ast.kind(handler)
        else {
            continue;
        };
        let Some(caught) = *type_ else {
            continue;
        };
        let NodeKind::Expr(Expr::BoolOp { op, .. }) = file.ast.kind(caught) else {
            continue;
        };
        let word = match op {
            BoolOperator::And => "and",
            BoolOperator::Or => "or",
        };
        let message = format!("exception to catch is the result of a binary `{word}` operation");
        found.push(file, caught, message);
    }
}
