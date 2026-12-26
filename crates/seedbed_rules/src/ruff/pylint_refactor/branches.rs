use seedbed_python::{CmpOperator, Expr, NodeId, NodeKind, Stmt, TextRange, TokenKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::pylint_refactor::names;
use crate::ruff::{comparable, if_chain};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const COLLAPSIBLE_ELSE_IF: Rule = Rule {
    name: "collapsible-else-if",
    summary: "an else block that holds only an if",
    advice: "write elif",
    origin: Origin::Ruff("PLR5501"),
    exempt_roles: &[],
    check: Check::File(check_collapsible_else_if),
};

pub(super) const IF_STMT_MIN_MAX: Rule = Rule {
    name: "if-stmt-min-max",
    summary: "an if statement that picks the smaller or larger value",
    advice: "assign min(...) or max(...)",
    origin: Origin::Ruff("PLR1730"),
    exempt_roles: &[],
    check: Check::File(check_if_stmt_min_max),
};

fn check_collapsible_else_if(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for node in ast.of_kind(NodeType::If) {
        if if_chain::is_elif(ast, node) {
            continue;
        }
        let Some(chain) = if_chain::read(ast, node) else {
            continue;
        };
        let [only] = chain.otherwise else {
            continue;
        };
        if !matches!(ast.kind(*only), NodeKind::Stmt(Stmt::If { .. })) {
            continue;
        }
        if let Some(range) = else_before(ast, ast.range(*only).start) {
            let message = "use `elif` instead of `else` then `if`".to_owned();
            found.push_range(&file.place, range, message);
        }
    }
}

fn else_before(ast: &Ast, offset: usize) -> Option<TextRange> {
    let tokens = ast.tokens();
    let end = tokens.partition_point(|token| token.range.start < offset);
    let mut before = tokens.get(..end)?.iter().rev();
    before
        .find(|token| token.kind == TokenKind::KwElse)
        .map(|token| token.range)
}

fn check_if_stmt_min_max(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::If) {
        if let Some(message) = picked(file.ast, node) {
            found.push(file, node, message);
        }
    }
}

fn picked(ast: &Ast, node: NodeId) -> Option<String> {
    let NodeKind::Stmt(Stmt::If { test, body, orelse }) = ast.kind(node) else {
        return None;
    };
    let ([only], 0) = (ast.list(*body), orelse.len) else {
        return None;
    };
    let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = ast.kind(*only) else {
        return None;
    };
    let [target] = ast.list(*targets) else {
        return None;
    };
    let NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    }) = ast.kind(*test)
    else {
        return None;
    };
    let ([op], [right]) = (ast.operators(*ops), ast.list(*comparators)) else {
        return None;
    };
    if if_chain::is_elif(ast, node) {
        return None;
    }
    let keeps_left = comparable::same(ast, *left, *target) && comparable::same(ast, *right, *value);
    let keeps_right = !keeps_left
        && comparable::same(ast, *left, *value)
        && comparable::same(ast, *right, *target);
    if !keeps_left && !keeps_right {
        return None;
    }
    let (function, flipped) = match (op, keeps_left) {
        (CmpOperator::Lt, true) | (CmpOperator::GtE, false) => ("max", false),
        (CmpOperator::LtE, true) | (CmpOperator::Gt, false) => ("max", true),
        (CmpOperator::Gt, true) | (CmpOperator::LtE, false) => ("min", false),
        (CmpOperator::GtE, true) | (CmpOperator::Lt, false) => ("min", true),
        (
            CmpOperator::Eq
            | CmpOperator::NotEq
            | CmpOperator::Is
            | CmpOperator::IsNot
            | CmpOperator::In
            | CmpOperator::NotIn,
            _,
        ) => return None,
    };
    let (first, second) = if flipped {
        (*right, *left)
    } else {
        (*left, *right)
    };
    let written = |node| names::written(ast, node);
    Some(format!(
        "replace the `if` statement with `{} = {function}({}, {})`",
        written(*target),
        written(first),
        written(second)
    ))
}
