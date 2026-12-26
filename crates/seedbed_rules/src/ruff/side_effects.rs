use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::Ast;
use seedbed_python_semantic::Place;

use crate::ruff::star_builtins;
use crate::run::FileContext;

pub(super) fn contains_effect(file: &FileContext<'_>, node: NodeId) -> bool {
    contains_effect_at(file, Place::file(node))
}

pub(super) fn contains_effect_at(file: &FileContext<'_>, place: Place) -> bool {
    let is_builtin = |node| star_builtins::is_unbound(file, Place { node, ..place });
    contains_effect_in(file.semantic.tree(file.ast, place), &is_builtin, place.node)
}

pub(super) fn contains_effect_in(
    ast: &Ast,
    is_builtin: &impl Fn(NodeId) -> bool,
    node: NodeId,
) -> bool {
    let mut waiting = vec![node];
    while let Some(node) = waiting.pop() {
        if has_effect(ast, is_builtin, node) {
            return true;
        }
        waiting.extend(ast.children(node));
    }
    false
}

fn has_effect(ast: &Ast, is_builtin: &impl Fn(NodeId) -> bool, node: NodeId) -> bool {
    let NodeKind::Expr(expression) = ast.kind(node) else {
        return false;
    };
    match expression {
        Expr::Call {
            func,
            args,
            keywords,
        } => args.len != 0 || keywords.len != 0 || !is_empty_initializer(ast, is_builtin, *func),
        Expr::BinOp { left, right, .. } => {
            !(is_safe_operand(ast, *left) && is_safe_operand(ast, *right))
        }
        Expr::NamedExpr { .. }
        | Expr::Await { .. }
        | Expr::DictComp { .. }
        | Expr::GeneratorExp { .. }
        | Expr::ListComp { .. }
        | Expr::SetComp { .. }
        | Expr::Subscript { .. }
        | Expr::Yield { .. }
        | Expr::YieldFrom { .. } => true,
        Expr::BoolOp { .. }
        | Expr::UnaryOp { .. }
        | Expr::Lambda { .. }
        | Expr::IfExp { .. }
        | Expr::Dict { .. }
        | Expr::Set { .. }
        | Expr::Compare { .. }
        | Expr::FormattedValue { .. }
        | Expr::Interpolation { .. }
        | Expr::JoinedStr { .. }
        | Expr::TemplateStr { .. }
        | Expr::Constant { .. }
        | Expr::Attribute { .. }
        | Expr::Starred { .. }
        | Expr::Name { .. }
        | Expr::List { .. }
        | Expr::Tuple { .. }
        | Expr::Slice { .. } => false,
    }
}

fn is_empty_initializer(ast: &Ast, is_builtin: &impl Fn(NodeId) -> bool, func: NodeId) -> bool {
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(func) else {
        return false;
    };
    matches!(
        &*ast.identifier(*id),
        "list" | "tuple" | "set" | "dict" | "frozenset"
    ) && is_builtin(func)
}

fn is_safe_operand(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(
            Expr::Constant { .. }
                | Expr::JoinedStr { .. }
                | Expr::List { .. }
                | Expr::Tuple { .. }
                | Expr::Set { .. }
                | Expr::Dict { .. }
                | Expr::ListComp { .. }
                | Expr::SetComp { .. }
                | Expr::DictComp { .. }
        )
    )
}
