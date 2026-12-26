use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::guard_tests;
use crate::ruff::if_chain::{self, Branch};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const COLLAPSIBLE_IF: Rule = Rule {
    name: "collapsible-if",
    summary: "nested if statements that one condition can replace",
    advice: "join the conditions with and",
    origin: Origin::Ruff("SIM102"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::If) {
        if let Some(start) = collapsible(file, node) {
            let message = "use one if statement with and instead of nested ifs";
            found.push(file, start, message.to_owned());
        }
    }
}

fn collapsible(file: &FileContext<'_>, node: NodeId) -> Option<NodeId> {
    let ast = file.ast;
    if if_chain::is_elif(ast, node) {
        return None;
    }
    let chain = if_chain::read(ast, node)?;
    let nested = nested_branch(ast, &chain.branches, chain.otherwise)?;
    if !holds_nested_if(ast, nested.body) {
        return None;
    }
    let outer = chain.branches.first()?.test;
    (!guard_tests::is_version_or_type_checking_test(file, outer)).then_some(nested.node)
}

fn nested_branch<'ast>(
    ast: &Ast,
    branches: &[Branch<'ast>],
    otherwise: &[NodeId],
) -> Option<Branch<'ast>> {
    let first = branches.first()?;
    let last = *branches.last()?;
    if !otherwise.is_empty() || first.body.len() > 1 {
        return None;
    }
    let is_refused =
        is_main_check(ast, last.test) || matches!(ast.constant(last.test), Some(Constant::Bool(_)));
    (!is_refused).then_some(last)
}

fn holds_nested_if(ast: &Ast, body: &[NodeId]) -> bool {
    let [only] = body else {
        return false;
    };
    matches!(ast.kind(*only), NodeKind::Stmt(Stmt::If { orelse, .. }) if orelse.len == 0)
}

fn is_main_check(ast: &Ast, test: NodeId) -> bool {
    let NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    }) = ast.kind(test)
    else {
        return false;
    };
    let ([_], [right]) = (ast.operators(*ops), ast.list(*comparators)) else {
        return false;
    };
    matches!(ast.kind(*left), NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == "__name__")
        && matches!(ast.constant(*right), Some(Constant::Text(value)) if value == "__main__")
}
