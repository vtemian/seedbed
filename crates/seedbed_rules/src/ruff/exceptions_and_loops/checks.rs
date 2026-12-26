use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use super::statements;
use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const TYPE_CHECK_WITHOUT_TYPE_ERROR: Rule = Rule {
    name: "type-check-without-type-error",
    summary: "a failed type check raises something other than TypeError",
    advice: "raise TypeError for a value of the wrong type",
    origin: Origin::Ruff("TRY004"),
    exempt_roles: &[],
    check: Check::File(check),
};

const CHECKS: [&str; 3] = ["isinstance", "issubclass", "callable"];

const EXCEPTIONS: [&str; 14] = [
    "ArithmeticError",
    "AssertionError",
    "AttributeError",
    "BufferError",
    "EOFError",
    "Exception",
    "ImportError",
    "LookupError",
    "MemoryError",
    "NameError",
    "ReferenceError",
    "RuntimeError",
    "SyntaxError",
    "SystemError",
];

struct Arm<'ast> {
    test: Option<NodeId>,
    body: &'ast [NodeId],
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::If) {
        if is_elif(site.ast, site.node) {
            continue;
        }
        check_chain(file, site, found);
    }
}

fn is_elif(ast: &Ast, node: NodeId) -> bool {
    ast.parent(node)
        .is_some_and(|parent| ast.is_sole_orelse_if(parent, node))
        && ast.text(ast.range(node)).starts_with("elif")
}

fn check_chain(file: &FileContext<'_>, site: Site<'_>, found: &mut Diagnostics) {
    let ast = site.ast;
    let arms = arms(ast, site.node);
    let Some(first) = arms.first().and_then(|arm| arm.test) else {
        return;
    };
    if !is_type_test(file, site, first) || !is_under_type_test(file, site) {
        return;
    }
    for arm in arms {
        if arm.test.is_some_and(|test| !is_type_test(file, site, test)) {
            return;
        }
        check_body(file, (site, arm.body), found);
    }
}

fn arms(ast: &Ast, head: NodeId) -> Vec<Arm<'_>> {
    let mut arms = Vec::new();
    let mut current = Some(head);
    while let Some(node) = current.take() {
        let NodeKind::Stmt(Stmt::If { test, body, orelse }) = ast.kind(node) else {
            break;
        };
        arms.push(Arm {
            test: Some(*test),
            body: ast.list(*body),
        });
        match ast.list(*orelse) {
            [only] if is_elif(ast, *only) => current = Some(*only),
            [] => {}
            other => arms.push(Arm {
                test: None,
                body: other,
            }),
        }
    }
    arms
}

fn is_under_type_test(file: &FileContext<'_>, site: Site<'_>) -> bool {
    let ast = site.ast;
    let Some(mut parent) = ast.parent(site.node) else {
        return true;
    };
    while is_elif(ast, parent) {
        let Some(above) = ast.parent(parent) else {
            break;
        };
        parent = above;
    }
    if let NodeKind::Stmt(Stmt::If { test, .. }) = ast.kind(parent) {
        return is_type_test(file, site, *test);
    }
    true
}

fn is_type_test(file: &FileContext<'_>, site: Site<'_>, test: NodeId) -> bool {
    let ast = site.ast;
    let mut waiting = vec![test];
    while let Some(node) = waiting.pop() {
        let kind = ast.kind(node);
        if let NodeKind::Expr(Expr::BoolOp { values, .. }) = kind {
            waiting.extend(ast.list(*values));
        } else if let NodeKind::Expr(Expr::UnaryOp { operand, .. }) = kind {
            waiting.push(*operand);
        } else if !matches!(kind, NodeKind::Expr(Expr::Call { func, .. })
            if statements::is_builtin(file, site, *func, &CHECKS))
        {
            return false;
        }
    }
    true
}

fn check_body(
    file: &FileContext<'_>,
    (site, body): (Site<'_>, &[NodeId]),
    found: &mut Diagnostics,
) {
    let ast = site.ast;
    for item in body {
        if leaves(ast, *item) {
            return;
        }
        let NodeKind::Stmt(Stmt::Raise { exc: Some(exc), .. }) = ast.kind(*item) else {
            continue;
        };
        let class = statements::callable(ast, *exc);
        if statements::is_bare_builtin(file, site, class, &EXCEPTIONS)
            || statements::is_bare_builtin(file, site, class, &["ValueError"])
        {
            let message = "prefer `TypeError` for an invalid type";
            found.push_range(&file.place, site.range(*item), message.to_owned());
        }
    }
}

fn leaves(ast: &Ast, statement: NodeId) -> bool {
    let mut is_leaving = false;
    statements::walk(ast, &[statement], |node| {
        is_leaving |= matches!(
            ast.kind(node),
            NodeKind::Stmt(Stmt::Return { .. } | Stmt::Break | Stmt::Continue)
        );
        !is_leaving && !statements::is_definition(ast.kind(node))
    });
    is_leaving
}
