use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::guard_tests;
use crate::ruff::if_chain::{self, Chain};
use crate::ruff::siblings;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const NEEDLESS_BOOL: Rule = Rule {
    name: "needless-bool",
    summary: "branches that only return True or False",
    advice: "return the condition",
    origin: Origin::Ruff("SIM103"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::If) {
        if let Some((start, negated)) = needless(file, node) {
            let message = if negated {
                "return the negated condition directly"
            } else {
                "return the condition directly"
            };
            found.push(file, start, message.to_owned());
        }
    }
}

fn needless(file: &FileContext<'_>, node: NodeId) -> Option<(NodeId, bool)> {
    let ast = file.ast;
    if if_chain::is_elif(ast, node) {
        return None;
    }
    let chain = if_chain::read(ast, node)?;
    let last = *chain.branches.last()?;
    let then = returned_bool(ast, last.body)?;
    let otherwise = otherwise_bool(ast, &chain, node)?;
    let outer = chain.branches.first()?.test;
    if then == otherwise || guard_tests::is_version_or_type_checking_test(file, outer) {
        return None;
    }
    Some((last.node, !then))
}

fn otherwise_bool(ast: &Ast, chain: &Chain<'_>, node: NodeId) -> Option<bool> {
    if !chain.otherwise.is_empty() {
        return returned_bool(ast, chain.otherwise);
    }
    if chain.branches.len() > 1 {
        return None;
    }
    let next = siblings::next_statement(ast, node)?;
    returned_bool(ast, &[next])
}

pub(super) fn returned_bool(ast: &Ast, statements: &[NodeId]) -> Option<bool> {
    let [only] = statements else {
        return None;
    };
    let NodeKind::Stmt(Stmt::Return { value: Some(value) }) = ast.kind(*only) else {
        return None;
    };
    if !matches!(ast.kind(*value), NodeKind::Expr(Expr::Constant { .. })) {
        return None;
    }
    match ast.constant(*value) {
        Some(Constant::Bool(value)) => Some(value),
        _ => None,
    }
}
