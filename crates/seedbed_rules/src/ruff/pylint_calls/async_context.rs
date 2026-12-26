use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Place, ScopeId, ScopeKind};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const AWAIT_OUTSIDE_ASYNC: Rule = Rule {
    name: "await-outside-async",
    summary: "await outside an async function",
    advice: "make the enclosing function async, or remove the await",
    origin: Origin::Ruff("PLE1142"),
    exempt_roles: &[],
    check: Check::File(check_await),
};

pub(super) const YIELD_FROM_IN_ASYNC_FUNCTION: Rule = Rule {
    name: "yield-from-in-async-function",
    summary: "yield from in an async function",
    advice: "use async for and yield each item",
    origin: Origin::Ruff("PLE1700"),
    exempt_roles: &[],
    check: Check::File(check_yield_from),
};

const AWAIT: &str = "`await` should be used within an async function";

const COMPREHENSIONS: [NodeType; 3] = [NodeType::ListComp, NodeType::SetComp, NodeType::DictComp];

fn check_await(file: &FileContext<'_>, found: &mut Diagnostics) {
    let statements = [NodeType::Await, NodeType::AsyncFor, NodeType::AsyncWith];
    for node in file.ast.of_kinds(&statements) {
        if is_outside(file, Place::file(node)) {
            found.push(file, node, AWAIT.to_owned());
        }
    }
    for comprehension in file.ast.of_kinds(&COMPREHENSIONS) {
        check_clauses(file, comprehension, found);
    }
}

fn check_clauses(file: &FileContext<'_>, node: NodeId, found: &mut Diagnostics) {
    for clause in file.ast.children(node) {
        if let NodeKind::Comprehension(comprehension) = file.ast.kind(clause)
            && comprehension.is_async != 0
            && is_outside(file, Place::file(node))
        {
            found.push(file, clause, AWAIT.to_owned());
        }
    }
}

pub(in crate::ruff) fn is_outside(file: &FileContext<'_>, place: Place) -> bool {
    !is_in_async_context(file, place) && !is_in_generator(file, place)
}

pub(in crate::ruff) fn is_in_async_function(file: &FileContext<'_>, place: Place) -> bool {
    let is_in_function = written_in(file, place)
        .is_some_and(|scope| file.semantic.scope(scope).kind == ScopeKind::Function);
    is_in_function && is_in_async_context(file, place)
}

pub(in crate::ruff) fn written_in(file: &FileContext<'_>, place: Place) -> Option<ScopeId> {
    let mut id = file.semantic.scope_of(place)?;
    while file.semantic.scope(id).kind == ScopeKind::Annotation {
        id = file.semantic.scope(id).parent?;
    }
    Some(id)
}

fn is_in_async_context(file: &FileContext<'_>, place: Place) -> bool {
    let mut next = file.semantic.scope_of(place);
    while let Some(id) = next {
        let scope = file.semantic.scope(id);
        match scope.kind {
            ScopeKind::Class | ScopeKind::Lambda => return false,
            ScopeKind::Function => return is_async_function(file, scope.place.node),
            ScopeKind::Module
            | ScopeKind::Comprehension
            | ScopeKind::Generator
            | ScopeKind::TypeParameters
            | ScopeKind::TypeVariable
            | ScopeKind::TypeAlias
            | ScopeKind::Annotation => next = scope.parent,
        }
    }
    false
}

fn is_async_function(file: &FileContext<'_>, function: NodeId) -> bool {
    matches!(
        file.ast.kind(function),
        NodeKind::Stmt(Stmt::AsyncFunctionDef { .. })
    )
}

fn is_in_generator(file: &FileContext<'_>, place: Place) -> bool {
    let mut next = file.semantic.scope_of(place);
    while let Some(id) = next {
        let scope = file.semantic.scope(id);
        if scope.kind == ScopeKind::Generator {
            return true;
        }
        next = scope.parent;
    }
    false
}

fn check_yield_from(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::YieldFrom) {
        if is_in_async_function(file, Place::file(node)) && !is_in_class_header(file.ast, node) {
            let message = "`yield from` statement in async function; use `async for` instead";
            found.push(file, node, message.to_owned());
        }
    }
}

fn is_in_class_header(ast: &Ast, node: NodeId) -> bool {
    let Some(statement) = ast.enclosing_statement(node) else {
        return false;
    };
    let NodeKind::Stmt(Stmt::ClassDef { decorator_list, .. }) = ast.kind(statement) else {
        return false;
    };
    let start = ast.range(node).start;
    let decorators = ast.list(*decorator_list);
    decorators
        .last()
        .is_none_or(|last| ast.range(*last).end <= start)
}
