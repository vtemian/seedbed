use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::sites;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ITERATION_OVER_SET: Rule = Rule {
    name: "iteration-over-set",
    summary: "a loop over a set of literals",
    advice: "loop over a tuple",
    origin: Origin::Ruff("PLC0208"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for statement in file.ast.of_kinds(&[NodeType::For, NodeType::AsyncFor]) {
        if let NodeKind::Stmt(Stmt::For { iter, .. } | Stmt::AsyncFor { iter, .. }) =
            file.ast.kind(statement)
            && is_set_of_literals(file.ast, *iter)
        {
            found.push(file, *iter, message());
        }
    }
    for site in sites::of_kind(file, NodeType::Comprehension) {
        if let NodeKind::Comprehension(generator) = site.ast.kind(site.node)
            && is_set_of_literals(site.ast, generator.iter)
        {
            found.push_range(&file.place, site.range(generator.iter), message());
        }
    }
}

fn message() -> String {
    "loop over a sequence such as a tuple, not a set".to_owned()
}

fn is_set_of_literals(ast: &Ast, node: NodeId) -> bool {
    let NodeKind::Expr(Expr::Set { elts }) = ast.kind(node) else {
        return false;
    };
    let elements = ast.list(*elts);
    let is_literal =
        |element: &NodeId| matches!(ast.kind(*element), NodeKind::Expr(Expr::Constant { .. }));
    if !elements.iter().all(is_literal) {
        return false;
    }
    let mut seen = HashSet::with_capacity(elements.len());
    elements
        .iter()
        .all(|element| seen.insert(value_of(ast, *element)))
}

#[derive(PartialEq, Eq, Hash)]
enum Value {
    Number(String, String),
    Other(String),
}

fn value_of(ast: &Ast, element: NodeId) -> Value {
    let zero = || "0".to_owned();
    match ast.constant(element) {
        Some(Constant::Bool(value)) => Value::Number(u8::from(value).to_string(), zero()),
        Some(Constant::Integer(value)) => match value.small() {
            Some(value) => Value::Number(value.to_string(), zero()),
            None => Value::Other(format!("{value:?}")),
        },
        Some(Constant::Float(value)) => Value::Number(real(value), zero()),
        Some(Constant::Imaginary(value)) => Value::Number(zero(), real(value)),
        constant => Value::Other(format!("{constant:?}")),
    }
}

fn real(value: f64) -> String {
    let whole = format!("{value:.0}");
    let is_whole = value.abs() < 18_446_744_073_709_551_616.0
        && whole.parse::<f64>().map(f64::to_bits) == Ok(value.to_bits());
    if is_whole {
        whole
    } else {
        format!("bits {}", value.to_bits())
    }
}
