use seedbed_python::{Expr, NodeId, NodeKind, Operator};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const COLLECTION_LITERAL_CONCATENATION: Rule = Rule {
    name: "collection-literal-concatenation",
    summary: "a list or tuple literal joined with +",
    advice: "unpack into one literal",
    origin: Origin::Ruff("RUF005"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Operand {
    List,
    Tuple,
    Splattable,
    Other,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::BinOp) {
        check_root(file, site, found);
    }
}

fn check_root(file: &FileContext<'_>, site: Site<'_>, found: &mut Diagnostics) {
    let ast = site.ast;
    if addition(ast, site.node).is_none() {
        return;
    }
    if ast
        .parent(site.node)
        .is_some_and(|parent| addition(ast, parent).is_some())
    {
        return;
    }
    if matches!(joined(ast, site.node), Operand::List | Operand::Tuple) {
        let message = "unpack into one literal instead of concatenating".to_owned();
        found.push_range(&file.place, site.range(site.node), message);
    }
}

fn addition(ast: &Ast, node: NodeId) -> Option<(NodeId, NodeId)> {
    let NodeKind::Expr(Expr::BinOp {
        left,
        op: Operator::Add,
        right,
    }) = ast.kind(node)
    else {
        return None;
    };
    Some((*left, *right))
}

fn joined(ast: &Ast, root: NodeId) -> Operand {
    let mut waiting = vec![(root, false)];
    let mut done = Vec::new();
    while let Some((node, is_ready)) = waiting.pop() {
        match addition(ast, node) {
            Some((left, right)) if !is_ready => {
                waiting.extend([(node, true), (right, false), (left, false)]);
            }
            Some(_) => {
                let right = done.pop().unwrap_or(Operand::Other);
                let left = done.pop().unwrap_or(Operand::Other);
                done.push(combined(left, right));
            }
            None => done.push(operand(ast, node)),
        }
    }
    done.pop().unwrap_or(Operand::Other)
}

fn operand(ast: &Ast, node: NodeId) -> Operand {
    let kind = ast.kind(node);
    if matches!(kind, NodeKind::Expr(Expr::List { .. })) {
        return Operand::List;
    }
    if matches!(kind, NodeKind::Expr(Expr::Tuple { .. })) {
        return Operand::Tuple;
    }
    let is_slice = matches!(
        kind,
        NodeKind::Expr(Expr::Subscript { slice, .. })
            if matches!(ast.kind(*slice), NodeKind::Expr(Expr::Slice { .. }))
    );
    let is_plain = matches!(
        kind,
        NodeKind::Expr(Expr::Call { .. } | Expr::Attribute { .. } | Expr::Name { .. })
    );
    if is_plain || is_slice {
        Operand::Splattable
    } else {
        Operand::Other
    }
}

fn combined(left: Operand, right: Operand) -> Operand {
    let (kind, splat) = if matches!(left, Operand::List | Operand::Tuple) {
        (left, right)
    } else if matches!(right, Operand::List | Operand::Tuple) {
        (right, left)
    } else {
        return Operand::Other;
    };
    if splat == Operand::Splattable || splat == kind {
        kind
    } else {
        Operand::Other
    }
}
