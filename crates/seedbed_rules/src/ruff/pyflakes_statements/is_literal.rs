use seedbed_python::{CmpOperator, Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::literals;
use crate::ruff::trees::{self, Tree};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const IS_LITERAL: Rule = Rule {
    name: "is-literal",
    summary: "an identity comparison with a literal",
    advice: "compare the values with == or !=",
    origin: Origin::Ruff("F632"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kind(NodeType::Compare) {
            check_comparison(file, (tree, node), found);
        }
    }
}

fn check_comparison(
    file: &FileContext<'_>,
    (tree, node): (Tree<'_>, NodeId),
    found: &mut Diagnostics,
) {
    let NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    }) = tree.ast.kind(node)
    else {
        return;
    };
    let mut before = *left;
    for (op, after) in tree
        .ast
        .operators(*ops)
        .iter()
        .zip(tree.ast.list(*comparators))
    {
        if is_identity(*op)
            && (is_compared_by_value(tree.ast, before) || is_compared_by_value(tree.ast, *after))
        {
            found.push_range(&file.place, tree.range(node), message(*op).to_owned());
        }
        before = *after;
    }
}

fn is_identity(op: CmpOperator) -> bool {
    matches!(op, CmpOperator::Is | CmpOperator::IsNot)
}

fn message(op: CmpOperator) -> &'static str {
    if matches!(op, CmpOperator::Is) {
        "use == to compare constant literals"
    } else {
        "use != to compare constant literals"
    }
}

fn is_compared_by_value(ast: &Ast, node: NodeId) -> bool {
    literals::is_constant_non_singleton(ast, node) || is_mutable_display(ast, node)
}

fn is_mutable_display(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(
            Expr::Set { .. }
                | Expr::SetComp { .. }
                | Expr::List { .. }
                | Expr::ListComp { .. }
                | Expr::Dict { .. }
                | Expr::DictComp { .. }
        )
    )
}
