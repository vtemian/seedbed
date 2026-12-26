use seedbed_python::{CmpOperator, Expr, NodeId, NodeKind, UnaryOperator};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::simplify_expressions::shared;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const YODA_CONDITIONS: Rule = Rule {
    name: "yoda-conditions",
    summary: "a comparison with the constant on the left",
    advice: "put the constant on the right",
    origin: Origin::Ruff("SIM300"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Likelihood {
    Unlikely,
    Probably,
    Definitely,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (tree, node) in shared::of_kind(file, NodeType::Compare) {
        let Some((left, op, right)) = shared::comparison(tree.ast, node) else {
            continue;
        };
        if is_ordering(op) && is_swapped(tree.ast, (left, right)) {
            let message = "Yoda condition: put the constant on the right";
            found.push_range(&file.place, tree.range(node), message.to_owned());
        }
    }
}

fn is_swapped(ast: &Ast, (left, right): (NodeId, NodeId)) -> bool {
    let written = likelihood(ast, left);
    written > Likelihood::Unlikely && written > likelihood(ast, right)
}

fn is_ordering(op: CmpOperator) -> bool {
    match op {
        CmpOperator::Eq
        | CmpOperator::NotEq
        | CmpOperator::Lt
        | CmpOperator::LtE
        | CmpOperator::Gt
        | CmpOperator::GtE => true,
        CmpOperator::Is | CmpOperator::IsNot | CmpOperator::In | CmpOperator::NotIn => false,
    }
}

fn likelihood(ast: &Ast, node: NodeId) -> Likelihood {
    let mut lowest = Likelihood::Definitely;
    let mut waiting = Vec::new();
    let mut next = Some(node);
    while let Some(node) = next.take().or_else(|| waiting.pop()) {
        let NodeKind::Expr(expression) = ast.kind(node) else {
            return Likelihood::Unlikely;
        };
        match expression {
            Expr::Constant { .. } => {}
            Expr::Name { id: name, .. } | Expr::Attribute { attr: name, .. } => {
                lowest = lowest.min(of_identifier(&ast.identifier(*name)));
            }
            Expr::Tuple { elts, .. } | Expr::List { elts, .. } => {
                waiting.extend_from_slice(ast.list(*elts));
            }
            Expr::Dict { keys, values } => {
                waiting.extend(ast.optional_list(*keys).iter().flatten());
                waiting.extend_from_slice(ast.list(*values));
            }
            Expr::BinOp { left, right, .. } => waiting.extend([*left, *right]),
            Expr::UnaryOp {
                op: UnaryOperator::UAdd | UnaryOperator::USub | UnaryOperator::Invert,
                operand,
            } => waiting.push(*operand),
            Expr::BoolOp { .. }
            | Expr::NamedExpr { .. }
            | Expr::UnaryOp {
                op: UnaryOperator::Not,
                ..
            }
            | Expr::Lambda { .. }
            | Expr::IfExp { .. }
            | Expr::Set { .. }
            | Expr::ListComp { .. }
            | Expr::SetComp { .. }
            | Expr::DictComp { .. }
            | Expr::GeneratorExp { .. }
            | Expr::Await { .. }
            | Expr::Yield { .. }
            | Expr::YieldFrom { .. }
            | Expr::Compare { .. }
            | Expr::Call { .. }
            | Expr::FormattedValue { .. }
            | Expr::Interpolation { .. }
            | Expr::JoinedStr { .. }
            | Expr::TemplateStr { .. }
            | Expr::Subscript { .. }
            | Expr::Starred { .. }
            | Expr::Slice { .. } => return Likelihood::Unlikely,
        }
    }
    lowest
}

fn of_identifier(name: &str) -> Likelihood {
    let is_constant = !name.chars().any(char::is_lowercase) && name.chars().any(char::is_uppercase);
    if is_constant {
        Likelihood::Probably
    } else {
        Likelihood::Unlikely
    }
}
