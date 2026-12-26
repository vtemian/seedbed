use seedbed_python::{CmpOperator, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::ScopeKind;

use crate::diagnostic::Diagnostics;
use crate::ruff::if_chain;
use crate::ruff::simplify_expressions::shared;
use crate::ruff::trees::Tree;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const NEGATE_EQUAL_OP: Rule = Rule {
    name: "negate-equal-op",
    summary: "a negated == comparison",
    advice: "compare with !=",
    origin: Origin::Ruff("SIM201"),
    exempt_roles: &[],
    check: Check::File(negate_equal),
};

pub(super) const NEGATE_NOT_EQUAL_OP: Rule = Rule {
    name: "negate-not-equal-op",
    summary: "a negated != comparison",
    advice: "compare with ==",
    origin: Origin::Ruff("SIM202"),
    exempt_roles: &[],
    check: Check::File(negate_not_equal),
};

pub(super) const DOUBLE_NEGATION: Rule = Rule {
    name: "double-negation",
    summary: "a double negation",
    advice: "drop both nots",
    origin: Origin::Ruff("SIM208"),
    exempt_roles: &[],
    check: Check::File(double),
};

const DUNDERS: &[&str] = &["__eq__", "__ne__", "__lt__", "__le__", "__gt__", "__ge__"];

fn negate_equal(file: &FileContext<'_>, found: &mut Diagnostics) {
    negated_comparisons(
        file,
        (CmpOperator::Eq, "write `!=` instead of negating `==`"),
        found,
    );
}

fn negate_not_equal(file: &FileContext<'_>, found: &mut Diagnostics) {
    negated_comparisons(
        file,
        (CmpOperator::NotEq, "write `==` instead of negating `!=`"),
        found,
    );
}

fn negated_comparisons(
    file: &FileContext<'_>,
    (wanted, message): (CmpOperator, &str),
    found: &mut Diagnostics,
) {
    for (tree, node) in shared::of_kind(file, NodeType::UnaryOp) {
        let is_wanted = shared::negated(tree.ast, node)
            .and_then(|operand| shared::comparison(tree.ast, operand))
            .is_some_and(|(_, op, _)| {
                matches!(
                    (op, wanted),
                    (CmpOperator::Eq, CmpOperator::Eq) | (CmpOperator::NotEq, CmpOperator::NotEq)
                )
            });
        if is_wanted && !is_guard(file, tree, node) && !is_in_dunder(file, tree, node) {
            found.push_range(&file.place, tree.range(node), message.to_owned());
        }
    }
}

fn is_guard(file: &FileContext<'_>, tree: Tree<'_>, node: NodeId) -> bool {
    let Some(mut statement) = tree.statement(file, node) else {
        return false;
    };
    let ast = file.ast;
    while if_chain::is_elif(ast, statement) {
        let outer = ast.parent(statement);
        let Some(outer) = outer.and_then(|outer| ast.enclosing_statement(outer)) else {
            return false;
        };
        statement = outer;
    }
    let NodeKind::Stmt(Stmt::If { body, .. }) = ast.kind(statement) else {
        return false;
    };
    matches!(
        ast.list(*body),
        [only] if matches!(ast.kind(*only), NodeKind::Stmt(Stmt::Raise { .. }))
    )
}

fn is_in_dunder(file: &FileContext<'_>, tree: Tree<'_>, node: NodeId) -> bool {
    let semantic = file.semantic;
    let Some(scope) = semantic.scope_of(tree.place(node)) else {
        return false;
    };
    let scope = semantic.scope(scope);
    scope.kind == ScopeKind::Function
        && file
            .ast
            .function_name(scope.place.node)
            .is_some_and(|name| DUNDERS.contains(&&*name))
}

fn double(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (tree, node) in shared::of_kind(file, NodeType::UnaryOp) {
        let is_double = shared::negated(tree.ast, node)
            .is_some_and(|operand| shared::negated(tree.ast, operand).is_some());
        if is_double {
            let message = "drop the double negation";
            found.push_range(&file.place, tree.range(node), message.to_owned());
        }
    }
}
