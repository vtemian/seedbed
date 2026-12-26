use seedbed_python::{Expr, NodeId, NodeKind, Operator, Stmt, TextRange};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::{
    Binding, BindingKind, DeclarationKind, Place, Resolution, ScopeId, ScopeKind, Symbol,
};

use crate::diagnostic::Diagnostics;
use crate::ruff::if_chain;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ENUMERATE_FOR_LOOP: Rule = Rule {
    name: "enumerate-for-loop",
    summary: "a counter incremented by hand in a for loop",
    advice: "use enumerate",
    origin: Origin::Ruff("SIM113"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::For) {
        check_loop(file, node, found);
    }
}

fn check_loop(file: &FileContext<'_>, node: NodeId, found: &mut Diagnostics) {
    let ast = file.ast;
    let NodeKind::Stmt(Stmt::For { body, .. }) = ast.kind(node) else {
        return;
    };
    let increments: Vec<(NodeId, NodeId)> = ast
        .list(*body)
        .iter()
        .filter_map(|statement| Some((*statement, increment_target(ast, *statement)?)))
        .collect();
    if increments.is_empty() || has_continue(ast, node) {
        return;
    }
    for (statement, target) in increments {
        if is_counter(file, node, target) {
            let name = ast.text(ast.range(target));
            let message = format!("use enumerate for the index variable `{name}`");
            found.push(file, statement, message);
        }
    }
}

fn increment_target(ast: &Ast, statement: NodeId) -> Option<NodeId> {
    let NodeKind::Stmt(Stmt::AugAssign {
        target,
        op: Operator::Add,
        value,
    }) = ast.kind(statement)
    else {
        return None;
    };
    let is_name = matches!(ast.kind(*target), NodeKind::Expr(Expr::Name { .. }));
    (is_name && is_integer(ast, *value, 1)).then_some(*target)
}

fn is_integer(ast: &Ast, node: NodeId, expected: u64) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Constant { .. }))
        && matches!(
            ast.constant(node),
            Some(Constant::Integer(value)) if value.small() == Some(expected)
        )
}

fn has_continue(ast: &Ast, node: NodeId) -> bool {
    let mut waiting = vec![node];
    while let Some(node) = waiting.pop() {
        let kind = ast.kind(node);
        if matches!(kind, NodeKind::Stmt(Stmt::Continue)) {
            return true;
        }
        let is_apart = matches!(
            kind,
            NodeKind::Stmt(
                Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. } | Stmt::ClassDef { .. },
            ) | NodeKind::Expr(_)
        );
        if !is_apart {
            waiting.extend(ast.children(node));
        }
    }
    false
}

fn is_counter(file: &FileContext<'_>, node: NodeId, target: NodeId) -> bool {
    let semantic = file.semantic;
    let Some(scope) = semantic.scope_of(Place::file(node)) else {
        return false;
    };
    let Some(reference) = semantic.reference_at(Place::file(target)) else {
        return false;
    };
    let Resolution::Symbol(symbol) = semantic.reference(reference).resolution else {
        return false;
    };
    let symbol = semantic.symbol(symbol);
    let used = file.ast.range(target).start;
    let Some(initial) = bindings(file, symbol)
        .filter(|binding| binding.range.start < used)
        .max_by_key(|binding| binding.range.start)
    else {
        return false;
    };
    starts_at_zero(file, initial)
        && !is_declared(file, symbol, scope)
        && is_beside(file, initial, node)
        && lives_only_in_loop(file, symbol, scope, (initial.range, file.ast.range(node)))
}

fn bindings<'run>(
    file: &FileContext<'run>,
    symbol: &'run Symbol,
) -> impl Iterator<Item = &'run Binding> + use<'run> {
    let semantic = file.semantic;
    symbol.bindings.iter().map(|id| semantic.binding(*id))
}

fn starts_at_zero(file: &FileContext<'_>, initial: &Binding) -> bool {
    if !matches!(
        initial.kind,
        BindingKind::Assignment | BindingKind::AnnotatedAssignment
    ) {
        return false;
    }
    bound_value(file.ast, initial.place.node).is_some_and(|value| is_integer(file.ast, value, 0))
}

fn bound_value(ast: &Ast, target: NodeId) -> Option<NodeId> {
    let mut current = target;
    let mut positions = Vec::new();
    while let Some(parent) = ast.parent(current) {
        if let NodeKind::Expr(Expr::Tuple { elts, .. } | Expr::List { elts, .. }) = ast.kind(parent)
        {
            positions.extend(ast.list(*elts).iter().position(|elt| elt.0 == current.0));
            current = parent;
            continue;
        }
        return element(ast, assigned_value(ast, parent)?, &positions);
    }
    None
}

fn assigned_value(ast: &Ast, statement: NodeId) -> Option<NodeId> {
    let NodeKind::Stmt(
        Stmt::Assign { value, .. }
        | Stmt::AnnAssign {
            value: Some(value), ..
        },
    ) = ast.kind(statement)
    else {
        return None;
    };
    Some(*value)
}

fn element(ast: &Ast, mut value: NodeId, positions: &[usize]) -> Option<NodeId> {
    for position in positions.iter().rev() {
        let NodeKind::Expr(Expr::Tuple { elts, .. } | Expr::List { elts, .. }) = ast.kind(value)
        else {
            return None;
        };
        value = *ast.list(*elts).get(*position)?;
    }
    Some(value)
}

fn is_declared(file: &FileContext<'_>, symbol: &Symbol, scope: ScopeId) -> bool {
    symbol.scope != scope
        || file.semantic.declarations().any(|declaration| {
            declaration.scope == scope
                && declaration.name == symbol.name
                && matches!(
                    declaration.kind,
                    DeclarationKind::Global | DeclarationKind::Nonlocal
                )
        })
}

fn is_beside(file: &FileContext<'_>, initial: &Binding, node: NodeId) -> bool {
    let ast = file.ast;
    let Some(statement) = ast.enclosing_statement(initial.place.node) else {
        return false;
    };
    let assigned = if_chain::statement_parent(ast, statement).map(|parent| parent.0);
    assigned == if_chain::statement_parent(ast, node).map(|parent| parent.0)
}

fn lives_only_in_loop(
    file: &FileContext<'_>,
    symbol: &Symbol,
    scope: ScopeId,
    (initial, looped): (TextRange, TextRange),
) -> bool {
    let semantic = file.semantic;
    let is_looped = |start: usize| (looped.start..looped.end).contains(&start);
    let inside = bindings(file, symbol)
        .filter(|binding| is_looped(binding.range.start))
        .count();
    if inside != 1 {
        return false;
    }
    let next = bindings(file, symbol)
        .map(|binding| binding.range.start)
        .filter(|start| *start >= looped.end)
        .min();
    symbol.references.iter().all(|id| {
        let reference = semantic.reference(*id);
        let start = reference.range.start;
        if start < initial.start || is_looped(start) {
            return true;
        }
        let is_deferred = reference.scope != scope
            && matches!(
                semantic.scope(reference.scope).kind,
                ScopeKind::Function | ScopeKind::Lambda
            );
        next.is_some_and(|next| is_deferred || start >= next)
    })
}
