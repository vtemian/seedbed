use seedbed_project::Role;
use seedbed_python::{Expr, NodeId, NodeKind, UnaryOperator};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::pylint_refactor::names;
use crate::ruff::seen_name;
use crate::ruff::trees::{self, Tree};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MAGIC_VALUE_COMPARISON: Rule = Rule {
    name: "magic-value-comparison",
    summary: "a comparison with a literal that has no name",
    advice: "name the value with a constant",
    origin: Origin::Ruff("PLR2004"),
    exempt_roles: &[Role::Test],
    check: Check::File(check_magic_value_comparison),
};

fn check_magic_value_comparison(file: &FileContext<'_>, found: &mut Diagnostics) {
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
    let ast = tree.ast;
    let NodeKind::Expr(Expr::Compare {
        left, comparators, ..
    }) = ast.kind(node)
    else {
        return;
    };
    let mut operands = vec![*left];
    operands.extend_from_slice(ast.list(*comparators));
    let literals: Vec<bool> = operands
        .iter()
        .map(|operand| literal(ast, *operand).is_some())
        .collect();
    if literals.windows(2).any(|pair| pair == [true, true]) {
        return;
    }
    for (at, operand) in operands.iter().enumerate() {
        if !is_magic(ast, *operand) {
            continue;
        }
        let beside = [at.checked_sub(1), at.checked_add(1)];
        let beside = beside.into_iter().flatten();
        if beside
            .filter_map(|at| operands.get(at))
            .any(|other| is_interpreter_version(file, tree, *other))
        {
            continue;
        }
        let value = names::written(ast, *operand);
        let message = format!("magic value in a comparison, name `{value}` with a constant");
        found.push_range(&file.place, tree.range(*operand), message);
    }
}

fn literal(ast: &Ast, node: NodeId) -> Option<(NodeId, Option<UnaryOperator>)> {
    let mut found = (node, None);
    if let NodeKind::Expr(Expr::UnaryOp { op, operand }) = ast.kind(node)
        && matches!(
            op,
            UnaryOperator::UAdd | UnaryOperator::USub | UnaryOperator::Invert
        )
    {
        found = (*operand, Some(*op));
    }
    matches!(ast.kind(found.0), NodeKind::Expr(Expr::Constant { .. })).then_some(found)
}

fn is_magic(ast: &Ast, node: NodeId) -> bool {
    let Some((value, sign)) = literal(ast, node) else {
        return false;
    };
    let negated = matches!(sign, Some(UnaryOperator::USub));
    let inverted = matches!(sign, Some(UnaryOperator::Invert));
    match ast.constant(value) {
        Some(Constant::Integer(integer)) => inverted || !matches!(integer.small(), Some(0 | 1)),
        Some(Constant::Float(number)) => {
            let is_one = number.to_bits() == 1.0_f64.to_bits();
            let is_zero = number.to_bits() == 0.0_f64.to_bits();
            inverted || !(is_one || is_zero && !negated)
        }
        Some(Constant::Imaginary(_)) => true,
        Some(
            Constant::Text(_)
            | Constant::Bytes(_)
            | Constant::Bool(_)
            | Constant::None
            | Constant::Ellipsis,
        )
        | None => false,
    }
}

fn is_interpreter_version(file: &FileContext<'_>, tree: Tree<'_>, node: NodeId) -> bool {
    let mut node = node;
    if let NodeKind::Expr(Expr::Subscript { value, .. }) = tree.ast.kind(node) {
        node = *value;
    }
    if !matches!(
        tree.ast.kind(node),
        NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
    ) {
        return false;
    }
    seen_name::qualified_name(file, tree.place(node)).is_some_and(|name| {
        let mut parts = name.path.split('.');
        parts.next() == Some("sys")
            && match parts.next() {
                Some("version" | "version_info") => true,
                Some("implementation") => parts.next() == Some("version"),
                Some(_) | None => false,
            }
    })
}
