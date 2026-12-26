use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, UnaryOperator};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::{constant_values, sites};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const POTENTIAL_INDEX_ERROR: Rule = Rule {
    name: "potential-index-error",
    summary: "an index outside a literal sequence",
    advice: "use an index within the sequence",
    origin: Origin::Ruff("PLE0643"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Subscript) {
        let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = site.ast.kind(site.node) else {
            continue;
        };
        let Some(length) = length(site.ast, *value) else {
            continue;
        };
        if is_outside(site.ast, *slice, length) {
            let message = "expression is likely to raise `IndexError`";
            found.push_range(&file.place, site.range(*slice), message.to_owned());
        }
    }
}

fn length(ast: &Ast, value: NodeId) -> Option<u64> {
    let NodeKind::Expr(Expr::Tuple { elts, .. } | Expr::List { elts, .. }) = ast.kind(value) else {
        return None;
    };
    let elements = ast.list(*elts);
    let is_unpacked = elements
        .iter()
        .any(|element| matches!(ast.kind(*element), NodeKind::Expr(Expr::Starred { .. })));
    if is_unpacked {
        return None;
    }
    u64::try_from(elements.len()).ok()
}

fn is_outside(ast: &Ast, slice: NodeId, length: u64) -> bool {
    let negated = if let NodeKind::Expr(Expr::UnaryOp {
        op: UnaryOperator::USub,
        operand,
    }) = ast.kind(slice)
    {
        Some(*operand)
    } else {
        None
    };
    let (operand, is_negated) = (negated.unwrap_or(slice), negated.is_some());
    let is_integer = matches!(
        ast.kind(operand),
        NodeKind::Expr(Expr::Constant { value, .. }) if matches!(value.kind, LiteralKind::Int)
    );
    if !is_integer {
        return false;
    }
    let Some(index) = constant_values::integer(ast, operand).and_then(|value| value.small()) else {
        return true;
    };
    if i64::try_from(index).is_err() {
        return true;
    }
    if is_negated {
        index > length
    } else {
        index >= length
    }
}
