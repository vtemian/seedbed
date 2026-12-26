use std::borrow::Cow;
use std::collections::HashMap;

use seedbed_python::{
    ExceptHandler, Expr, ExprContext, NodeId, NodeKind, Pattern, Stmt, TextRange,
};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::run::FileContext;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Form {
    Function,
    Parameter,
    Rest,
    Other,
}

#[derive(Clone)]
pub(super) struct Bound<'file> {
    pub(super) node: NodeId,
    pub(super) name: Cow<'file, str>,
    pub(super) form: Form,
}

const BINDING: [NodeType; 9] = [
    NodeType::FunctionDef,
    NodeType::AsyncFunctionDef,
    NodeType::Arg,
    NodeType::MatchMapping,
    NodeType::Name,
    NodeType::Attribute,
    NodeType::ExceptHandler,
    NodeType::MatchAs,
    NodeType::MatchStar,
];

pub(super) fn first_bindings(ast: &Ast, counted: fn(&Bound<'_>) -> bool) -> Vec<Bound<'_>> {
    let mut first: HashMap<Cow<'_, str>, Bound<'_>> = HashMap::new();
    for bound in ast.of_kinds(&BINDING).filter_map(|node| binding(ast, node)) {
        if !counted(&bound) {
            continue;
        }
        let is_earliest = first
            .get(&bound.name)
            .is_none_or(|kept| ast.range(bound.node).start < ast.range(kept.node).start);
        if is_earliest {
            first.insert(bound.name.clone(), bound);
        }
    }
    first.into_values().collect()
}

pub(super) fn is_dunder(name: &str) -> bool {
    name.starts_with("__") && name.ends_with("__")
}

pub(super) fn report(
    file: &FileContext<'_>,
    node: NodeId,
    message: String,
    found: &mut Diagnostics,
) {
    let subject = file
        .ast
        .dotted_name(node)
        .or_else(|| file.ast.enclosing_dotted_name(node));
    match subject {
        Some(subject) => found.push_named(file, node, &subject, message),
        None => found.push(file, node, message),
    }
}

fn binding(ast: &Ast, node: NodeId) -> Option<Bound<'_>> {
    let (range, form) = bound_range(ast, ast.kind(node))?;
    Some(Bound {
        node,
        name: ast.identifier(range),
        form,
    })
}

fn bound_range(ast: &Ast, kind: &NodeKind) -> Option<(TextRange, Form)> {
    if let NodeKind::Stmt(Stmt::FunctionDef { name, .. } | Stmt::AsyncFunctionDef { name, .. }) =
        kind
    {
        return Some((*name, Form::Function));
    }
    if let NodeKind::Arg(arg) = kind {
        return Some((arg.arg, Form::Parameter));
    }
    if let NodeKind::Pattern(Pattern::MatchMapping { rest, .. }) = kind {
        return rest.map(|range| (range, Form::Rest));
    }
    stored(ast, kind).map(|range| (range, Form::Other))
}

fn stored(ast: &Ast, kind: &NodeKind) -> Option<TextRange> {
    if let NodeKind::Expr(Expr::Name {
        id,
        ctx: ExprContext::Store,
    }) = kind
    {
        return Some(*id);
    }
    if let NodeKind::Expr(Expr::Attribute {
        value,
        attr,
        ctx: ExprContext::Store,
    }) = kind
    {
        return is_owner(ast, *value).then_some(*attr);
    }
    captured(kind)
}

fn captured(kind: &NodeKind) -> Option<TextRange> {
    if let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { name, .. })
    | NodeKind::Pattern(Pattern::MatchAs { name, .. } | Pattern::MatchStar { name }) = kind
    {
        return *name;
    }
    None
}

fn is_owner(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Name { id, .. }) if matches!(&*ast.identifier(*id), "self" | "cls")
    )
}
