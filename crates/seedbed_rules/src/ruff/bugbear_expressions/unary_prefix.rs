use seedbed_python::{Expr, NodeKind, UnaryOperator};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::trees;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNARY_PREFIX_INCREMENT_DECREMENT: Rule = Rule {
    name: "unary-prefix-increment-decrement",
    summary: "a doubled unary + or -, which does not increment or decrement",
    advice: "write x += 1 or x -= 1",
    origin: Origin::Ruff("B002"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kind(NodeType::UnaryOp) {
            let NodeKind::Expr(Expr::UnaryOp { op, operand }) = tree.ast.kind(node) else {
                continue;
            };
            let NodeKind::Expr(Expr::UnaryOp { op: inner, .. }) = tree.ast.kind(*operand) else {
                continue;
            };
            let message = match (op, inner) {
                (UnaryOperator::UAdd, UnaryOperator::UAdd) => {
                    "Python does not support the unary prefix increment operator (`++`)"
                }
                (UnaryOperator::USub, UnaryOperator::USub) => {
                    "Python does not support the unary prefix decrement operator (`--`)"
                }
                (
                    UnaryOperator::Invert
                    | UnaryOperator::Not
                    | UnaryOperator::UAdd
                    | UnaryOperator::USub,
                    _,
                ) => continue,
            };
            found.push_range(&file.place, tree.range(node), message.to_owned());
        }
    }
}
