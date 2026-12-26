use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Place, ScopeId};

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const YIELD_IN_FOR_LOOP: Rule = Rule {
    name: "yield-in-for-loop",
    summary: "a for loop that only yields what it iterates",
    advice: "use yield from",
    origin: Origin::Ruff("UP028"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for statement in file.ast.of_kinds(&[NodeType::For, NodeType::AsyncFor]) {
        let Some(value) = yielded(file.ast, statement) else {
            continue;
        };
        let in_async = file
            .ast
            .enclosing_function(statement)
            .is_some_and(|function| {
                matches!(
                    file.ast.kind(function),
                    NodeKind::Stmt(Stmt::AsyncFunctionDef { .. })
                )
            });
        let Some(scope) = file.semantic.scope_of(Place::file(statement)) else {
            continue;
        };
        if in_async
            || names(file.ast, value)
                .iter()
                .any(|name| is_read(file, scope, *name))
        {
            continue;
        }
        let message = "use yield from instead of yielding in a for loop".to_owned();
        found.push(file, statement, message);
    }
}

fn yielded(ast: &Ast, statement: NodeId) -> Option<NodeId> {
    let NodeKind::Stmt(
        Stmt::For {
            target,
            body,
            orelse,
            ..
        }
        | Stmt::AsyncFor {
            target,
            body,
            orelse,
            ..
        },
    ) = ast.kind(statement)
    else {
        return None;
    };
    let [only] = ast.list(*body) else {
        return None;
    };
    if orelse.len != 0 {
        return None;
    }
    let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(*only) else {
        return None;
    };
    let NodeKind::Expr(Expr::Yield { value: Some(value) }) = ast.kind(*value) else {
        return None;
    };
    is_same(ast, *target, *value).then_some(*value)
}

fn is_same(ast: &Ast, target: NodeId, value: NodeId) -> bool {
    let mut waiting = vec![(target, value)];
    while let Some((left, right)) = waiting.pop() {
        match (ast.kind(left), ast.kind(right)) {
            (
                NodeKind::Expr(Expr::Name { id: left, .. }),
                NodeKind::Expr(Expr::Name { id: right, .. }),
            ) if ast.identifier(*left) == ast.identifier(*right) => {}
            (
                NodeKind::Expr(Expr::Tuple { elts: left, .. }),
                NodeKind::Expr(Expr::Tuple { elts: right, .. }),
            ) if left.len == right.len => {
                let left = ast.list(*left).iter().copied();
                waiting.extend(left.zip(ast.list(*right).iter().copied()));
            }
            _ => return false,
        }
    }
    true
}

fn names(ast: &Ast, value: NodeId) -> Vec<NodeId> {
    let mut found = Vec::new();
    let mut waiting = vec![value];
    while let Some(node) = waiting.pop() {
        if matches!(ast.kind(node), NodeKind::Expr(Expr::Name { .. })) {
            found.push(node);
        }
        if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(node) {
            waiting.extend(ast.list(*elts));
        }
    }
    found
}

fn is_read(file: &FileContext<'_>, scope: ScopeId, name: NodeId) -> bool {
    let read = file.semantic.reference_at(Place::file(name));
    read.is_some_and(|read| {
        let name = file.semantic.reference(read);
        binding_facts::linear(file).is_read_besides(scope, name.name, name.range.start)
    })
}
