use seedbed_python::{ExceptHandler, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const RETURN_IN_TRY_EXCEPT_FINALLY: Rule = Rule {
    name: "return-in-try-except-finally",
    summary: "a return in finally that overrides an earlier return",
    advice: "return after the try statement",
    origin: Origin::Ruff("SIM107"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kinds(&[NodeType::Try, NodeType::TryStar]) {
        if let Some(last) = overriding_return(file.ast, node) {
            let message = "a return in finally overrides the earlier return";
            found.push(file, last, message.to_owned());
        }
    }
}

fn overriding_return(ast: &Ast, node: NodeId) -> Option<NodeId> {
    let NodeKind::Stmt(
        Stmt::Try {
            body,
            handlers,
            finalbody,
            ..
        }
        | Stmt::TryStar {
            body,
            handlers,
            finalbody,
            ..
        },
    ) = ast.kind(node)
    else {
        return None;
    };
    let last = first_return(ast, ast.list(*finalbody))?;
    let returns_earlier = first_return(ast, ast.list(*body)).is_some()
        || ast
            .list(*handlers)
            .iter()
            .any(|handler| handler_returns(ast, *handler));
    returns_earlier.then_some(last)
}

fn first_return(ast: &Ast, statements: &[NodeId]) -> Option<NodeId> {
    statements
        .iter()
        .copied()
        .find(|statement| matches!(ast.kind(*statement), NodeKind::Stmt(Stmt::Return { .. })))
}

fn handler_returns(ast: &Ast, handler: NodeId) -> bool {
    matches!(
        ast.kind(handler),
        NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { body, .. })
            if first_return(ast, ast.list(*body)).is_some()
    )
}
