use std::borrow::Cow;
use std::collections::HashMap;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{BindingKind, DeclarationKind, NameId, Place, ScopeId};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

type Globals = HashMap<(ScopeId, NameId), TextRange>;

pub(super) const GLOBAL_AT_MODULE_LEVEL: Rule = Rule {
    name: "global-at-module-level",
    summary: "a global statement at module level",
    advice: "delete it: module names are already global",
    origin: Origin::Ruff("PLW0604"),
    exempt_roles: &[],
    check: Check::File(at_module_level),
};

pub(super) const GLOBAL_STATEMENT: Rule = Rule {
    name: "global-statement",
    summary: "a global name rebound from a global statement",
    advice: "pass the value in and return it, or keep it on an object",
    origin: Origin::Ruff("PLW0603"),
    exempt_roles: &[],
    check: Check::File(rebound),
};

pub(super) const GLOBAL_VARIABLE_NOT_ASSIGNED: Rule = Rule {
    name: "global-variable-not-assigned",
    summary: "a global statement for a name the scope never assigns",
    advice: "delete the global statement",
    origin: Origin::Ruff("PLW0602"),
    exempt_roles: &[],
    check: Check::File(not_assigned),
};

fn declared(file: &FileContext<'_>) -> Globals {
    let mut globals = Globals::new();
    for declaration in file.semantic.declarations() {
        if declaration.kind != DeclarationKind::Global {
            continue;
        }
        let key = (declaration.scope, declaration.name);
        let range = globals.entry(key).or_insert(declaration.range);
        if declaration.range.start > range.start {
            *range = declaration.range;
        }
    }
    globals
}

fn at_module_level(file: &FileContext<'_>, found: &mut Diagnostics) {
    let module = file.semantic.module_scope();
    let mut last = None;
    for declaration in file.semantic.declarations() {
        let is_new = last != Some(declaration.node.0);
        if declaration.kind == DeclarationKind::Global && declaration.scope == module && is_new {
            last = Some(declaration.node.0);
            let message = "`global` at module level is redundant".to_owned();
            found.push(file, declaration.node, message);
        }
    }
}

fn not_assigned(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut globals = declared(file);
    let module = file.semantic.module_scope();
    globals.retain(|(scope, _), _| *scope != module);
    if globals.is_empty() {
        return;
    }
    let mut assigned = Vec::new();
    for (_, binding) in file.semantic.bindings() {
        if binding.kind == BindingKind::Declaration {
            continue;
        }
        let key = (binding.written_in, binding.name);
        if globals
            .get(&key)
            .is_some_and(|range| binding.range.start >= range.start)
        {
            assigned.push(key);
        }
    }
    for key in assigned {
        globals.remove(&key);
    }
    for range in globals.into_values() {
        let name = file.ast.identifier(range);
        let message = format!("using global for `{name}` but no assignment is done");
        found.push_range(&file.place, range, message);
    }
}

fn rebound(file: &FileContext<'_>, found: &mut Diagnostics) {
    let globals: HashMap<(ScopeId, Cow<'_, str>), TextRange> = declared(file)
        .into_iter()
        .map(|((scope, _), range)| ((scope, file.ast.identifier(range)), range))
        .collect();
    if globals.is_empty() {
        return;
    }
    let kinds = [
        NodeType::FunctionDef,
        NodeType::AsyncFunctionDef,
        NodeType::ClassDef,
        NodeType::Import,
        NodeType::ImportFrom,
        NodeType::Assign,
        NodeType::AugAssign,
        NodeType::Delete,
    ];
    for statement in file.ast.of_kinds(&kinds) {
        let Some(scope) = file.semantic.scope_of(Place::file(statement)) else {
            continue;
        };
        for name in bound_names(file.ast, statement) {
            let key = (scope, name);
            if let Some(range) = globals.get(&key) {
                let name = &key.1;
                let message =
                    format!("using the global statement to update `{name}` is discouraged");
                found.push_range(&file.place, *range, message);
            }
        }
    }
}

fn bound_names(ast: &Ast, statement: NodeId) -> Vec<Cow<'_, str>> {
    if let NodeKind::Stmt(
        Stmt::FunctionDef { name, .. }
        | Stmt::AsyncFunctionDef { name, .. }
        | Stmt::ClassDef { name, .. },
    ) = ast.kind(statement)
    {
        return vec![ast.identifier(*name)];
    }
    if let NodeKind::Stmt(Stmt::Import { names } | Stmt::ImportFrom { names, .. }) =
        ast.kind(statement)
    {
        let aliases = ast.list(*names).iter();
        return aliases
            .filter_map(|alias| imported_as(ast, *alias))
            .collect();
    }
    if let NodeKind::Stmt(Stmt::Assign { targets, .. } | Stmt::Delete { targets }) =
        ast.kind(statement)
    {
        let targets = ast.list(*targets).iter();
        return targets
            .filter_map(|target| written_name(ast, *target))
            .collect();
    }
    if let NodeKind::Stmt(Stmt::AugAssign { target, .. }) = ast.kind(statement) {
        return written_name(ast, *target).into_iter().collect();
    }
    Vec::new()
}

fn imported_as(ast: &Ast, node: NodeId) -> Option<Cow<'_, str>> {
    let NodeKind::Alias(alias) = ast.kind(node) else {
        return None;
    };
    Some(ast.identifier(alias.asname.unwrap_or(alias.name)))
}

fn written_name(ast: &Ast, node: NodeId) -> Option<Cow<'_, str>> {
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) else {
        return None;
    };
    Some(ast.identifier(*id))
}
