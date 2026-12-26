use std::collections::HashMap;

use seedbed_python::{BoolOperator, CmpOperator, Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::called_names;
use crate::ruff::pylint_refactor::names;
use crate::ruff::trees::{self, Tree};
use crate::ruff::{comparable, side_effects};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const REPEATED_EQUALITY_COMPARISON: Rule = Rule {
    name: "repeated-equality-comparison",
    summary: "one value compared with several others one at a time",
    advice: "test membership: x in {a, b}",
    origin: Origin::Ruff("PLR1714"),
    exempt_roles: &[],
    check: Check::File(check_repeated_equality_comparison),
};

struct Compared {
    value: NodeId,
    against: Vec<(usize, NodeId)>,
}

fn check_repeated_equality_comparison(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kind(NodeType::BoolOp) {
            check_operation(file, (tree, node), found);
        }
    }
}

fn check_operation(
    file: &FileContext<'_>,
    (tree, node): (Tree<'_>, NodeId),
    found: &mut Diagnostics,
) {
    let ast = tree.ast;
    let NodeKind::Expr(Expr::BoolOp { op, values }) = ast.kind(node) else {
        return;
    };
    let joined = match op {
        BoolOperator::Or => "in",
        BoolOperator::And => "not in",
    };
    for compared in gather(file, tree, ast.list(*values), *op) {
        for run in compared
            .against
            .chunk_by(|first, next| first.0 + 1 == next.0)
        {
            let [(_, head), rest @ ..] = run else {
                continue;
            };
            if rest.is_empty()
                || rest
                    .iter()
                    .all(|(_, other)| comparable::same(ast, *head, *other))
            {
                continue;
            }
            let written = |node| names::written(ast, node);
            let members: Vec<String> = run.iter().map(|(_, other)| written(*other)).collect();
            let message = format!(
                "repeated comparisons, test membership: `{} {joined} ({})`",
                written(compared.value),
                members.join(", ")
            );
            found.push_range(&file.place, tree.range(node), message);
        }
    }
}

fn gather(
    file: &FileContext<'_>,
    tree: Tree<'_>,
    values: &[NodeId],
    joined_by: BoolOperator,
) -> Vec<Compared> {
    let ast = tree.ast;
    let mut all: Vec<Compared> = Vec::new();
    let mut named: HashMap<String, Vec<usize>> = HashMap::new();
    for (at, value) in values.iter().enumerate() {
        let Some((left, right)) = sides(file, tree, *value, joined_by) else {
            continue;
        };
        for (one, other) in [(left, right), (right, left)] {
            let Some(name) = last_name(ast, one) else {
                continue;
            };
            let bucket = named.entry(name).or_default();
            let known = bucket.iter().copied().find(|index| {
                all.get(*index)
                    .is_some_and(|known| comparable::same(ast, known.value, one))
            });
            let index = known.unwrap_or_else(|| {
                bucket.push(all.len());
                all.push(Compared {
                    value: one,
                    against: Vec::new(),
                });
                all.len() - 1
            });
            if let Some(compared) = all.get_mut(index) {
                compared.against.push((at, other));
            }
        }
    }
    all
}

fn last_name(ast: &Ast, node: NodeId) -> Option<String> {
    let NodeKind::Expr(Expr::Name { id: name, .. } | Expr::Attribute { attr: name, .. }) =
        ast.kind(node)
    else {
        return None;
    };
    Some(ast.identifier(*name).into_owned())
}

fn sides(
    file: &FileContext<'_>,
    tree: Tree<'_>,
    value: NodeId,
    joined_by: BoolOperator,
) -> Option<(NodeId, NodeId)> {
    let ast = tree.ast;
    let NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    }) = ast.kind(value)
    else {
        return None;
    };
    let ([op], [right]) = (ast.operators(*ops), ast.list(*comparators)) else {
        return None;
    };
    let joins = matches!(
        (joined_by, *op),
        (BoolOperator::Or, CmpOperator::Eq) | (BoolOperator::And, CmpOperator::NotEq)
    );
    if !joins || comparable::same(ast, *left, *right) {
        return None;
    }
    if side_effects::contains_effect_at(file, tree.place(value))
        || reads_platform(file, tree, value)
    {
        return None;
    }
    Some((*left, *right))
}

fn reads_platform(file: &FileContext<'_>, tree: Tree<'_>, value: NodeId) -> bool {
    let mut waiting = vec![value];
    while let Some(node) = waiting.pop() {
        let is_name = matches!(
            tree.ast.kind(node),
            NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
        );
        if is_name
            && called_names::path(file, tree.place(node))
                .is_some_and(|name| name == "sys.version_info" || name == "sys.platform")
        {
            return true;
        }
        waiting.extend(tree.ast.children(node));
    }
    false
}
