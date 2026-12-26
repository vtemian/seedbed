use std::collections::HashSet;

use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::Ast;

use crate::ruff::binding_facts;
use crate::run::FileContext;

pub(super) fn of_assignments(file: &FileContext<'_>) -> Option<HashSet<String>> {
    let (ast, semantic) = (file.ast, file.semantic);
    let symbol = semantic.symbol_named(semantic.module_scope(), "__all__")?;
    let mut is_assigned = false;
    for binding in &semantic.symbol(symbol).bindings {
        let target = semantic.binding(*binding).place.node;
        if ast.enclosing_function(target).is_some() || ast.enclosing_class(target).is_some() {
            continue;
        }
        is_assigned |= assigns(ast, target);
    }
    is_assigned.then(|| {
        let exported = binding_facts::linear(file).exported().iter();
        exported.map(|export| export.name.clone()).collect()
    })
}

fn assigns(ast: &Ast, target: NodeId) -> bool {
    let Some(NodeKind::Stmt(statement)) = ast.parent(target).map(|parent| ast.kind(parent)) else {
        return false;
    };
    if let Stmt::Assign { targets, .. } = statement {
        return ast.list(*targets).first().map(|first| first.0) == Some(target.0);
    }
    matches!(
        statement,
        Stmt::AnnAssign { value: Some(_), .. } | Stmt::AugAssign { .. }
    )
}
