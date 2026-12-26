use seedbed_python::{ExceptHandler, Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const RAISE_WITHOUT_FROM_INSIDE_EXCEPT: Rule = Rule {
    name: "raise-without-from-inside-except",
    summary: "raise inside except without from",
    advice: "raise ... from err, or from None",
    origin: Origin::Ruff("B904"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for handler in ast.of_kind(NodeType::ExceptHandler) {
        let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { name, body, .. }) =
            ast.kind(handler)
        else {
            continue;
        };
        for raise in raises(ast, ast.list(*body), *name) {
            let message = "within `except`, raise with `from err` or `from None`";
            found.push(file, raise, message.to_owned());
        }
    }
}

fn raises(ast: &Ast, body: &[NodeId], name: Option<TextRange>) -> Vec<NodeId> {
    let mut waiting = body.to_vec();
    let mut raises = Vec::new();
    while let Some(statement) = waiting.pop() {
        if let NodeKind::Stmt(Stmt::Raise {
            exc: Some(exc),
            cause: None,
        }) = ast.kind(statement)
        {
            if !is_reraise(ast, *exc, name) {
                raises.push(statement);
            }
            continue;
        }
        wait_for_bodies(ast, statement, &mut waiting);
    }
    raises
}

fn wait_for_bodies(ast: &Ast, statement: NodeId, waiting: &mut Vec<NodeId>) {
    let kind = ast.kind(statement);
    if let NodeKind::Stmt(Stmt::If { body, orelse, .. }) = kind {
        waiting.extend_from_slice(ast.list(*body));
        waiting.extend_from_slice(ast.list(*orelse));
    }
    if let NodeKind::Stmt(
        Stmt::While { body, .. }
        | Stmt::With { body, .. }
        | Stmt::AsyncWith { body, .. }
        | Stmt::For { body, .. }
        | Stmt::AsyncFor { body, .. },
    ) = kind
    {
        waiting.extend_from_slice(ast.list(*body));
    }
    if let NodeKind::Stmt(Stmt::Match { cases, .. }) = kind {
        for case in ast.list(*cases) {
            wait_for_case(ast, *case, waiting);
        }
    }
}

fn wait_for_case(ast: &Ast, case: NodeId, waiting: &mut Vec<NodeId>) {
    if let NodeKind::MatchCase(case) = ast.kind(case) {
        waiting.extend_from_slice(ast.list(case.body));
    }
}

fn is_reraise(ast: &Ast, exc: NodeId, name: Option<TextRange>) -> bool {
    let (NodeKind::Expr(Expr::Name { id, .. }), Some(name)) = (ast.kind(exc), name) else {
        return false;
    };
    ast.identifier(*id) == ast.identifier(name)
}
