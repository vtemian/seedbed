use seedbed_python::{CmpOperator, Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::called_names;
use crate::ruff::pylint_refactor::names;
use crate::ruff::trees::{self, Tree};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const COMPARISON_OF_CONSTANT: Rule = Rule {
    name: "comparison-of-constant",
    summary: "two literals compared with each other",
    advice: "replace the comparison with its result",
    origin: Origin::Ruff("PLR0133"),
    exempt_roles: &[],
    check: Check::File(check_comparison_of_constant),
};

pub(super) const COMPARISON_WITH_ITSELF: Rule = Rule {
    name: "comparison-with-itself",
    summary: "a value compared with itself",
    advice: "compare two different values or remove the comparison",
    origin: Origin::Ruff("PLR0124"),
    exempt_roles: &[],
    check: Check::File(check_comparison_with_itself),
};

fn pairs(ast: &Ast, node: NodeId) -> Vec<(NodeId, CmpOperator, NodeId)> {
    let NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    }) = ast.kind(node)
    else {
        return Vec::new();
    };
    let mut before = *left;
    let after = ast.operators(*ops).iter().zip(ast.list(*comparators));
    after
        .map(|(op, right)| (std::mem::replace(&mut before, *right), *op, *right))
        .collect()
}

fn check_comparison_of_constant(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (tree, pair) in comparisons(file) {
        let (left, _, right) = pair;
        if is_literal(tree.ast, left) && is_literal(tree.ast, right) {
            report(file, (tree, pair), "two constants compared", found);
        }
    }
}

type Pair = (NodeId, CmpOperator, NodeId);

fn comparisons<'file>(file: &FileContext<'file>) -> impl Iterator<Item = (Tree<'file>, Pair)> {
    trees::with_quoted(file).flat_map(|tree| {
        let nodes = tree.ast.of_kind(NodeType::Compare);
        nodes.flat_map(move |node| {
            pairs(tree.ast, node)
                .into_iter()
                .map(move |pair| (tree, pair))
        })
    })
}

fn report(
    file: &FileContext<'_>,
    (tree, (left, op, right)): (Tree<'_>, Pair),
    what: &str,
    found: &mut Diagnostics,
) {
    let written = |node| names::written(tree.ast, node);
    let message = format!(
        "{what}, replace `{} {} {}`",
        written(left),
        symbol(op),
        written(right)
    );
    found.push_range(&file.place, tree.range(left), message);
}

fn is_literal(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Constant { .. }))
}

fn symbol(op: CmpOperator) -> &'static str {
    match op {
        CmpOperator::Eq => "==",
        CmpOperator::NotEq => "!=",
        CmpOperator::Lt => "<",
        CmpOperator::LtE => "<=",
        CmpOperator::Gt => ">",
        CmpOperator::GtE => ">=",
        CmpOperator::Is => "is",
        CmpOperator::IsNot => "is not",
        CmpOperator::In => "in",
        CmpOperator::NotIn => "not in",
    }
}

const STEADY: &[&str] = &["id", "len", "type", "int", "bool", "str", "repr", "bytes"];

fn check_comparison_with_itself(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (tree, pair) in comparisons(file) {
        let (left, _, right) = pair;
        if is_same(file, tree, left, right) {
            report(file, (tree, pair), "name compared with itself", found);
        }
    }
}

fn is_same(file: &FileContext<'_>, tree: Tree<'_>, left: NodeId, right: NodeId) -> bool {
    let ast = tree.ast;
    match (ast.kind(left), ast.kind(right)) {
        (
            NodeKind::Expr(Expr::Name { id: left, .. }),
            NodeKind::Expr(Expr::Name { id: right, .. }),
        ) => ast.identifier(*left) == ast.identifier(*right),
        (NodeKind::Expr(Expr::Call { .. }), NodeKind::Expr(Expr::Call { .. })) => {
            let (Some((first, argument)), Some((second, other))) =
                (single_argument(ast, left), single_argument(ast, right))
            else {
                return false;
            };
            if argument != other {
                return false;
            }
            let Some(name) = called_names::builtin(file, tree.place(first)) else {
                return false;
            };
            STEADY.contains(&name.as_str())
                && called_names::builtin(file, tree.place(second))
                    .is_some_and(|other| other == name)
        }
        _ => false,
    }
}

fn single_argument(ast: &Ast, node: NodeId) -> Option<(NodeId, std::borrow::Cow<'_, str>)> {
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(node)
    else {
        return None;
    };
    let ([argument], 0) = (ast.list(*args), keywords.len) else {
        return None;
    };
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*argument) else {
        return None;
    };
    Some((*func, ast.identifier(*id)))
}
