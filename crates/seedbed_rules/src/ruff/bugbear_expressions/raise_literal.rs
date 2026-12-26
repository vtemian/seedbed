use seedbed_python::{Expr, NodeKind, Stmt};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const RAISE_LITERAL: Rule = Rule {
    name: "raise-literal",
    summary: "a raise of a literal",
    advice: "raise an exception instance",
    origin: Origin::Ruff("B016"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for statement in file.ast.of_kind(NodeType::Raise) {
        let NodeKind::Stmt(Stmt::Raise {
            exc: Some(raised), ..
        }) = file.ast.kind(statement)
        else {
            continue;
        };
        if matches!(
            file.ast.kind(*raised),
            NodeKind::Expr(Expr::Constant { .. })
        ) {
            let message = "cannot raise a literal; did you intend to return it or raise an \
                           exception?";
            found.push(file, *raised, message.to_owned());
        }
    }
}
