use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use super::shared;
use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const EMPTY_BUILDERS: &[&str] = &[
    "builtins.list",
    "builtins.tuple",
    "builtins.set",
    "builtins.dict",
    "builtins.frozenset",
];

pub(super) const USELESS_COMPARISON: Rule = Rule {
    name: "useless-comparison",
    summary: "a comparison whose result is thrown away",
    advice: "assert it, return it or remove it",
    origin: Origin::Ruff("B015"),
    exempt_roles: &[],
    check: Check::File(check_comparison),
};

pub(super) const USELESS_EXPRESSION: Rule = Rule {
    name: "useless-expression",
    summary: "an expression statement with no effect",
    advice: "assign it to a variable or remove it",
    origin: Origin::Ruff("B018"),
    exempt_roles: &[],
    check: Check::File(check_expression),
};

fn statements(ast: &Ast) -> impl Iterator<Item = (NodeId, NodeId)> {
    ast.of_kind(NodeType::Expr).filter_map(|statement| {
        let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(statement) else {
            return None;
        };
        Some((statement, *value))
    })
}

fn check_comparison(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (statement, value) in statements(file.ast) {
        if !matches!(file.ast.kind(value), NodeKind::Expr(Expr::Compare { .. })) {
            continue;
        }
        let message = if ends_a_function(file.ast, statement) {
            "pointless comparison at end of function scope; did you mean to return it?"
        } else {
            "pointless comparison; did you mean to assign a value, or to `assert` it?"
        };
        found.push(file, value, message.to_owned());
    }
}

fn ends_a_function(ast: &Ast, statement: NodeId) -> bool {
    let Some(parent) = ast.parent(statement) else {
        return false;
    };
    let NodeKind::Stmt(Stmt::FunctionDef { body, .. } | Stmt::AsyncFunctionDef { body, .. }) =
        ast.kind(parent)
    else {
        return false;
    };
    ast.list(*body)
        .last()
        .is_some_and(|last| last.0 == statement.0)
}

fn check_expression(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (_, value) in statements(file.ast) {
        if is_left_alone(file.ast, value) {
            continue;
        }
        let message = if !has_effect(file, value) {
            "found useless expression; either assign it to a variable or remove it"
        } else if matches!(file.ast.kind(value), NodeKind::Expr(Expr::Attribute { .. })) {
            "found useless attribute access; either assign it to a variable or remove it"
        } else {
            continue;
        };
        found.push(file, value, message.to_owned());
    }
}

fn is_left_alone(ast: &Ast, value: NodeId) -> bool {
    let kind = ast.kind(value);
    if let NodeKind::Expr(Expr::Constant { value, .. }) = kind {
        return matches!(value.kind, LiteralKind::Str | LiteralKind::Ellipsis);
    }
    matches!(
        kind,
        NodeKind::Expr(Expr::Compare { .. } | Expr::JoinedStr { .. })
    )
}

fn has_effect(file: &FileContext<'_>, value: NodeId) -> bool {
    shared::descendants(file.ast, &[value]).any(|node| is_effect(file, node))
}

fn is_effect(file: &FileContext<'_>, node: NodeId) -> bool {
    let kind = file.ast.kind(node);
    if let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = kind
    {
        return args.len > 0 || keywords.len > 0 || !builds_empty(file, *func);
    }
    if let NodeKind::Expr(Expr::BinOp { left, right, .. }) = kind {
        return !is_safe_operand(file.ast, *left) || !is_safe_operand(file.ast, *right);
    }
    matches!(
        kind,
        NodeKind::Expr(
            Expr::NamedExpr { .. }
                | Expr::Await { .. }
                | Expr::DictComp { .. }
                | Expr::GeneratorExp { .. }
                | Expr::ListComp { .. }
                | Expr::SetComp { .. }
                | Expr::Subscript { .. }
                | Expr::Yield { .. }
                | Expr::YieldFrom { .. }
        )
    )
}

fn builds_empty(file: &FileContext<'_>, func: NodeId) -> bool {
    let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(func) else {
        return false;
    };
    let written = &*file.ast.identifier(*id);
    EMPTY_BUILDERS.iter().any(|path| {
        path.strip_prefix("builtins.") == Some(written) && shared::is_named(file, func, path)
    })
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
