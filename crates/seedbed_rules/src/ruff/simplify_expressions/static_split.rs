use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, UnaryOperator};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::{call_arguments, simplify_expressions::shared};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const SPLIT_STATIC_STRING: Rule = Rule {
    name: "split-static-string",
    summary: "a split of a literal string",
    advice: "write the list",
    origin: Origin::Ruff("SIM905"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (tree, node) in shared::of_kind(file, NodeType::Call) {
        if let Some(method) = split_of_literal(tree.ast, node) {
            let message = format!("write a list instead of calling `str.{method}` on a literal");
            found.push_range(&file.place, tree.range(node), message);
        }
    }
}

fn split_of_literal(ast: &Ast, call: NodeId) -> Option<&'static str> {
    let call = call_arguments::call(ast, call)?;
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(call.func) else {
        return None;
    };
    if !matches!(shared::literal(ast, *value), Some(LiteralKind::Str)) {
        return None;
    }
    let method = match &*ast.identifier(*attr) {
        "split" => "split",
        "rsplit" => "rsplit",
        _ => return None,
    };
    let maxsplit = call.argument("maxsplit", 1);
    let separator = call.argument("sep", 0);
    let is_static = maxsplit.is_none_or(|maxsplit| is_small_integer(ast, maxsplit))
        && separator.is_none_or(|separator| {
            matches!(
                shared::literal(ast, separator),
                Some(LiteralKind::Str | LiteralKind::None)
            )
        });
    is_static.then_some(method)
}

fn is_small_integer(ast: &Ast, node: NodeId) -> bool {
    let number = if let NodeKind::Expr(Expr::UnaryOp {
        op: UnaryOperator::USub,
        operand,
    }) = ast.kind(node)
    {
        *operand
    } else {
        node
    };
    matches!(
        ast.constant(number),
        Some(Constant::Integer(value))
            if value.small().is_some_and(|small| i32::try_from(small).is_ok())
    )
}
