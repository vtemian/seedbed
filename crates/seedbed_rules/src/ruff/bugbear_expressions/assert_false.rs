use seedbed_python::{Expr, LiteralKind, NodeKind, Stmt};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ASSERT_FALSE: Rule = Rule {
    name: "assert-false",
    summary: "assert False, which python -O removes",
    advice: "raise AssertionError()",
    origin: Origin::Ruff("B011"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for statement in file.ast.of_kind(NodeType::Assert) {
        let NodeKind::Stmt(Stmt::Assert { test, .. }) = file.ast.kind(statement) else {
            continue;
        };
        let NodeKind::Expr(Expr::Constant { value, .. }) = file.ast.kind(*test) else {
            continue;
        };
        if matches!(value.kind, LiteralKind::False) {
            let message = "do not `assert False` (`python -O` removes these calls), raise \
                           `AssertionError()`";
            found.push(file, *test, message.to_owned());
        }
    }
}
