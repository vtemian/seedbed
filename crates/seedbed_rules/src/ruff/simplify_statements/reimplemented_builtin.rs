use seedbed_python::{CmpOperator, Expr, NodeId, NodeKind, Stmt, UnaryOperator};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Place, ScopeKind};

use crate::diagnostic::Diagnostics;
use crate::ruff::generated_width::{
    self, COMPREHENSION, COMPREHENSION_ELEMENT, COMPREHENSION_TARGET, NOT,
};
use crate::ruff::simplify_statements::needless_bool::returned_bool;
use crate::ruff::{line_width, siblings};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const REIMPLEMENTED_BUILTIN: Rule = Rule {
    name: "reimplemented-builtin",
    summary: "a loop that does what any or all does",
    advice: "call any or all",
    origin: Origin::Ruff("SIM110"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy)]
struct Loop<'ast> {
    returns: bool,
    test: NodeId,
    target: NodeId,
    iter: NodeId,
    orelse: &'ast [NodeId],
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::For) {
        check_loop(file, node, found);
    }
}

fn check_loop(file: &FileContext<'_>, node: NodeId, found: &mut Diagnostics) {
    let ast = file.ast;
    let Some(shape) = shape(ast, node) else {
        return;
    };
    if !is_in_function(file, node) {
        return;
    }
    let Some(last) = terminal(ast, node, shape.orelse) else {
        return;
    };
    if last == shape.returns || yields(ast, shape.target) || yields(ast, shape.test) {
        return;
    }
    if !line_width::fits_after_indent(ast, ast.range(node).start, width(ast, shape)) {
        return;
    }
    let builtin = if shape.returns { "any" } else { "all" };
    let message = format!("use `return {builtin}(...)` instead of the for loop");
    found.push(file, node, message);
}

fn width(ast: &Ast, shape: Loop<'_>) -> usize {
    let element = if shape.returns {
        generated_width::of(ast, shape.test, COMPREHENSION_ELEMENT)
    } else {
        negated_width(ast, shape.test)
    };
    "return any( for  in )".len()
        + element
        + generated_width::of(ast, shape.target, COMPREHENSION_TARGET)
        + generated_width::of(ast, shape.iter, COMPREHENSION)
}

fn shape(ast: &Ast, node: NodeId) -> Option<Loop<'_>> {
    let NodeKind::Stmt(Stmt::For {
        target,
        iter,
        body,
        orelse,
        ..
    }) = ast.kind(node)
    else {
        return None;
    };
    let [only] = ast.list(*body) else {
        return None;
    };
    let NodeKind::Stmt(Stmt::If {
        test,
        body,
        orelse: otherwise,
    }) = ast.kind(*only)
    else {
        return None;
    };
    if otherwise.len != 0 {
        return None;
    }
    Some(Loop {
        returns: returned_bool(ast, ast.list(*body))?,
        test: *test,
        target: *target,
        iter: *iter,
        orelse: ast.list(*orelse),
    })
}

fn terminal(ast: &Ast, node: NodeId, orelse: &[NodeId]) -> Option<bool> {
    if !orelse.is_empty() {
        return returned_bool(ast, orelse);
    }
    let next = siblings::next_statement(ast, node)?;
    returned_bool(ast, &[next])
}

fn is_in_function(file: &FileContext<'_>, node: NodeId) -> bool {
    file.semantic
        .scope_of(Place::file(node))
        .is_some_and(|scope| file.semantic.scope(scope).kind == ScopeKind::Function)
}

fn yields(ast: &Ast, node: NodeId) -> bool {
    let mut waiting = vec![node];
    while let Some(node) = waiting.pop() {
        if matches!(
            ast.kind(node),
            NodeKind::Expr(Expr::Await { .. } | Expr::Yield { .. } | Expr::YieldFrom { .. })
        ) {
            return true;
        }
        waiting.extend(ast.children(node));
    }
    false
}

fn negated_width(ast: &Ast, test: NodeId) -> usize {
    let kind = ast.kind(test);
    if let NodeKind::Expr(Expr::UnaryOp {
        op: UnaryOperator::Not,
        operand,
    }) = kind
    {
        return generated_width::of(ast, *operand, COMPREHENSION_ELEMENT);
    }
    if let NodeKind::Expr(Expr::Compare { ops, .. }) = kind
        && let [op] = ast.operators(*ops)
    {
        return generated_width::of(ast, test, COMPREHENSION_ELEMENT)
            + generated_width::compare_operator(negated(*op))
            - generated_width::compare_operator(*op);
    }
    "not ".len() + generated_width::of(ast, test, NOT)
}

fn negated(op: CmpOperator) -> CmpOperator {
    match op {
        CmpOperator::Eq => CmpOperator::NotEq,
        CmpOperator::NotEq => CmpOperator::Eq,
        CmpOperator::Lt => CmpOperator::GtE,
        CmpOperator::LtE => CmpOperator::Gt,
        CmpOperator::Gt => CmpOperator::LtE,
        CmpOperator::GtE => CmpOperator::Lt,
        CmpOperator::Is => CmpOperator::IsNot,
        CmpOperator::IsNot => CmpOperator::Is,
        CmpOperator::In => CmpOperator::NotIn,
        CmpOperator::NotIn => CmpOperator::In,
    }
}
