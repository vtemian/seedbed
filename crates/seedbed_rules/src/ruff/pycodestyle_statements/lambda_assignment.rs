use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const LAMBDA_ASSIGNMENT: Rule = Rule {
    name: "lambda-assignment",
    summary: "a lambda assigned to a name",
    advice: "write a def",
    origin: Origin::Ruff("E731"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let kinds = [NodeType::Assign, NodeType::AnnAssign];
    for statement in file.ast.of_kinds(&kinds) {
        if assigns_lambda(file.ast, statement) {
            let message = "do not assign a `lambda` expression, use a `def`".to_owned();
            found.push(file, statement, message);
        }
    }
}

fn assigns_lambda(ast: &Ast, statement: NodeId) -> bool {
    match ast.kind(statement) {
        NodeKind::Stmt(Stmt::Assign { targets, value, .. }) => {
            matches!(ast.list(*targets), [only] if is_name(ast, *only)) && is_lambda(ast, *value)
        }
        NodeKind::Stmt(Stmt::AnnAssign {
            target,
            value: Some(value),
            ..
        }) => is_name(ast, *target) && is_lambda(ast, *value) && !in_class(ast, statement),
        NodeKind::Mod(_)
        | NodeKind::Stmt(_)
        | NodeKind::Expr(_)
        | NodeKind::Comprehension(_)
        | NodeKind::ExceptHandler(_)
        | NodeKind::Arguments(_)
        | NodeKind::Arg(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::MatchCase(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_) => false,
    }
}

fn is_name(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Name { .. }))
}

fn is_lambda(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Lambda { .. }))
}

fn in_class(ast: &Ast, statement: NodeId) -> bool {
    let class = ast.enclosing_class(statement);
    let function = ast.enclosing_function(statement);
    class.is_some_and(|class| {
        function.is_none_or(|function| ast.position(function) < ast.position(class))
    })
}
