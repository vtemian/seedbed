use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Binding, Place, ScopeId, ScopeKind};

use crate::ruff::binding_facts::{self, Flavor};
use crate::run::FileContext;

pub(super) fn of<'file>(file: &FileContext<'file>) -> Vec<&'file Binding> {
    let linear = binding_facts::linear(file);
    let reads_locals = scopes_reading_locals(file);
    let finals = linear.finals().iter();
    finals
        .filter(|id| !linear.is_used(**id))
        .map(|id| file.semantic.binding(*id))
        .filter(|binding| {
            let name = file.semantic.name(binding.name);
            is_local_value(file, binding)
                && !binding_facts::is_traceback_name(name)
                && !binding_facts::is_dummy(name)
                && !linear.is_declared_elsewhere(binding)
                && !reads_locals.contains(&binding.written_in)
        })
        .collect()
}

fn scopes_reading_locals(file: &FileContext<'_>) -> HashSet<ScopeId> {
    file.ast
        .of_kind(NodeType::Call)
        .filter(|call| {
            let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(*call) else {
                return false;
            };
            matches!(
                file.ast.kind(*func),
                NodeKind::Expr(Expr::Name { id, .. }) if file.ast.identifier(*id) == "locals"
            )
        })
        .filter_map(|call| file.semantic.scope_of(Place::file(call)))
        .filter(|scope| file.semantic.scope(*scope).kind == ScopeKind::Function)
        .collect()
}

fn is_local_value(file: &FileContext<'_>, binding: &Binding) -> bool {
    matches!(
        file.semantic.scope(binding.written_in).kind,
        ScopeKind::Function | ScopeKind::Lambda
    ) && matches!(
        binding_facts::flavor(file, binding),
        Flavor::Assignment | Flavor::With
    )
}

pub(super) fn is_unpacked(ast: &Ast, target: NodeId) -> bool {
    let mut top = target;
    while let Some(parent) = ast.parent(top) {
        if let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = ast.kind(parent) {
            let all = ast
                .list(*targets)
                .iter()
                .all(|item| is_sequence(ast, *item));
            let inside = all || is_sequence(ast, top);
            let spread = is_sequence(ast, *value);
            return inside && (!spread || !all);
        }
        if let NodeKind::WithItem(item) = ast.kind(parent) {
            return item
                .optional_vars
                .is_some_and(|vars| matches!(ast.kind(vars), NodeKind::Expr(Expr::Tuple { .. })));
        }
        if matches!(ast.kind(parent), NodeKind::Stmt(_)) {
            return false;
        }
        top = parent;
    }
    false
}

fn is_sequence(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Tuple { .. } | Expr::List { .. } | Expr::Set { .. })
    )
}
