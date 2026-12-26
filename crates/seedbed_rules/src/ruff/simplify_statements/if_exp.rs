use seedbed_python::{BoolOperator, Expr, NodeId, NodeKind, Stmt, UnaryOperator};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::generated_width::{self, ASSIGN, IF_EXP};
use crate::ruff::if_chain;
use crate::ruff::{comparable, guard_tests, line_width, side_effects};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const IF_ELSE_BLOCK_INSTEAD_OF_IF_EXP: Rule = Rule {
    name: "if-else-block-instead-of-if-exp",
    summary: "an if and else that only assign one name",
    advice: "assign a conditional expression",
    origin: Origin::Ruff("SIM108"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy)]
struct Assigned {
    target: NodeId,
    body: NodeId,
    test: NodeId,
    otherwise: NodeId,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::If) {
        check_if(file, node, found);
    }
}

fn check_if(file: &FileContext<'_>, node: NodeId, found: &mut Diagnostics) {
    let ast = file.ast;
    let Some(assigned) = assigned(ast, node) else {
        return;
    };
    if guard_tests::is_version_or_type_checking_test(file, assigned.test) {
        return;
    }
    let width = replacement_width(file, assigned);
    if !line_width::fits_after_indent(ast, ast.range(node).start, width) {
        return;
    }
    let message = "assign a conditional expression instead of an if and else";
    found.push(file, node, message.to_owned());
}

fn assigned(ast: &Ast, node: NodeId) -> Option<Assigned> {
    if if_chain::is_elif(ast, node) {
        return None;
    }
    let chain = if_chain::read(ast, node)?;
    let [branch] = chain.branches.as_slice() else {
        return None;
    };
    let (target, body) = assignment(ast, branch.body)?;
    let (other, otherwise) = assignment(ast, chain.otherwise)?;
    let is_same_name = comparable::same(ast, target, other);
    (is_same_name && !suspends(ast, body) && !suspends(ast, otherwise)).then_some(Assigned {
        target,
        body,
        test: branch.test,
        otherwise,
    })
}

fn assignment(ast: &Ast, statements: &[NodeId]) -> Option<(NodeId, NodeId)> {
    let [only] = statements else {
        return None;
    };
    let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = ast.kind(*only) else {
        return None;
    };
    let [target] = ast.list(*targets) else {
        return None;
    };
    matches!(ast.kind(*target), NodeKind::Expr(Expr::Name { .. })).then_some((*target, *value))
}

fn suspends(ast: &Ast, value: NodeId) -> bool {
    matches!(
        ast.kind(value),
        NodeKind::Expr(Expr::Yield { .. } | Expr::YieldFrom { .. } | Expr::Await { .. })
    )
}

fn replacement_width(file: &FileContext<'_>, assigned: Assigned) -> usize {
    let ast = file.ast;
    let target = generated_width::of(ast, assigned.target, ASSIGN) + " = ".len();
    let value = match binary_operator(file, assigned) {
        Some(operator) => {
            let (keyword, level) = match operator {
                BoolOperator::Or => (" or ".len(), 32),
                BoolOperator::And => (" and ".len(), 34),
            };
            generated_width::of(ast, assigned.body, level)
                + keyword
                + generated_width::of(ast, assigned.otherwise, level)
        }
        None => {
            generated_width::of(ast, assigned.body, IF_EXP + 1)
                + " if  else ".len()
                + generated_width::of(ast, assigned.test, IF_EXP + 1)
                + generated_width::of(ast, assigned.otherwise, IF_EXP)
        }
    };
    target + value
}

fn binary_operator(file: &FileContext<'_>, assigned: Assigned) -> Option<BoolOperator> {
    let ast = file.ast;
    let Assigned { test, body, .. } = assigned;
    let operator = if comparable::same(ast, test, body) {
        BoolOperator::Or
    } else if negates(ast, test, body) || negates(ast, body, test) {
        BoolOperator::And
    } else {
        return None;
    };
    (!side_effects::contains_effect(file, test)).then_some(operator)
}

fn negates(ast: &Ast, negation: NodeId, value: NodeId) -> bool {
    matches!(
        ast.kind(negation),
        NodeKind::Expr(Expr::UnaryOp {
            op: UnaryOperator::Not,
            operand,
        }) if comparable::same(ast, *operand, value)
    )
}
