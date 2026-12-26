use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const RAISE_NOT_IMPLEMENTED: Rule = Rule {
    name: "raise-not-implemented",
    summary: "raising NotImplemented",
    advice: "raise NotImplementedError",
    origin: Origin::Ruff("F901"),
    exempt_roles: &[],
    check: Check::File(check_raise_not_implemented),
};

fn check_raise_not_implemented(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::Raise) {
        let NodeKind::Stmt(Stmt::Raise { exc: Some(exc), .. }) = file.ast.kind(node) else {
            continue;
        };
        let raised = if let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(*exc) {
            *func
        } else {
            *exc
        };
        if is_not_implemented(file.ast, raised) {
            let message = "raise NotImplementedError, not NotImplemented";
            found.push(file, raised, message.to_owned());
        }
    }
}

fn is_not_implemented(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == "NotImplemented"
    )
}
