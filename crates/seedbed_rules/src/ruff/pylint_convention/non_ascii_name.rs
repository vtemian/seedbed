use std::collections::{HashMap, HashSet};

use seedbed_python::{Expr, NodeKind, Stmt, TextRange};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{BindingKind, Declaration, DeclarationKind, ScopeId, ScopeKind};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const NON_ASCII_NAME: Rule = Rule {
    name: "non-ascii-name",
    summary: "a name with a non-ASCII character",
    advice: "rename it with ASCII characters",
    origin: Origin::Ruff("PLC2401"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if file.ast.source().is_ascii() {
        return;
    }
    for (_, binding) in file.semantic.bindings() {
        let is_named_here = match binding.kind {
            BindingKind::Import(_) | BindingKind::HandlerEnd | BindingKind::Deletion => false,
            BindingKind::Parameter
            | BindingKind::TypeParameter
            | BindingKind::Function
            | BindingKind::Class
            | BindingKind::TypeAlias
            | BindingKind::Assignment
            | BindingKind::AugmentedAssignment
            | BindingKind::AnnotatedAssignment
            | BindingKind::Declaration
            | BindingKind::NamedExpression
            | BindingKind::For
            | BindingKind::Comprehension
            | BindingKind::With
            | BindingKind::MatchCapture
            | BindingKind::ExceptHandler => binding.place.quoted.is_none(),
        };
        let is_export = binding.scope == file.semantic.module_scope()
            && file.semantic.name(binding.name) == "__all__";
        if is_named_here && !is_export {
            report(file, binding.range, found);
        }
    }
    for declaration in file.semantic.declarations() {
        if binds(file, declaration) {
            report(file, declaration.range, found);
        }
    }
    report_synthesized(file, found);
    for statement in file.ast.of_kind(NodeType::AnnAssign) {
        if let NodeKind::Stmt(Stmt::AnnAssign {
            target,
            value: None,
            simple: 0,
            ..
        }) = file.ast.kind(statement)
            && matches!(file.ast.kind(*target), NodeKind::Expr(Expr::Name { .. }))
        {
            report(file, file.ast.range(*target), found);
        }
    }
}

fn report(file: &FileContext<'_>, range: TextRange, found: &mut Diagnostics) {
    let name = file.ast.text(range);
    if !name.is_ascii() {
        let message = format!("name {name} contains a non-ASCII character");
        found.push_range(&file.place, range, message);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Declared {
    is_deferred: bool,
    owner_start: usize,
    start: usize,
    end: usize,
}

fn report_synthesized(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut last = HashMap::new();
    for declaration in file.semantic.declarations() {
        let name = file.ast.identifier(declaration.range);
        let is_global = declaration.kind == DeclarationKind::Global
            && declaration.scope != file.semantic.module_scope();
        if is_global && !file.ast.text(declaration.range).is_ascii() {
            let scope = file.semantic.scope(declaration.scope);
            let declared = Declared {
                is_deferred: is_in_function(file, scope.parent),
                owner_start: file.ast.range(scope.place.node).start,
                start: declaration.range.start,
                end: declaration.range.end,
            };
            last.insert((declared.owner_start, name), declared);
        }
    }
    let mut ordered: Vec<_> = last
        .into_iter()
        .map(|((_, name), declared)| (declared, name))
        .collect();
    ordered.sort_unstable();
    let mut added = HashSet::new();
    for (declared, name) in ordered {
        if !added.contains(&name) && !is_bound_in_module(file, &name, declared) {
            let range = TextRange {
                start: declared.start,
                end: declared.end,
            };
            report(file, range, found);
            added.insert(name);
        }
    }
}

fn is_in_function(file: &FileContext<'_>, from: Option<ScopeId>) -> bool {
    let mut next = from;
    while let Some(id) = next {
        let scope = file.semantic.scope(id);
        if matches!(scope.kind, ScopeKind::Function | ScopeKind::Lambda) {
            return true;
        }
        next = scope.parent;
    }
    false
}

fn is_bound_in_module(file: &FileContext<'_>, name: &str, declared: Declared) -> bool {
    let module = file.semantic.module_scope();
    let Some(symbol) = file.semantic.symbol_named(module, name) else {
        return false;
    };
    file.semantic
        .symbol(symbol)
        .bindings
        .iter()
        .map(|id| file.semantic.binding(*id))
        .rfind(|binding| {
            binding.written_in == module
                && (declared.is_deferred || binding.range.start < declared.owner_start)
        })
        .is_some_and(|binding| !binding.kind.unbinds())
}

fn binds(file: &FileContext<'_>, declaration: &Declaration) -> bool {
    if declaration.scope == file.semantic.module_scope() {
        return false;
    }
    if declaration.kind == DeclarationKind::Global {
        return true;
    }
    let name = file.ast.identifier(declaration.range);
    let mut next = file.semantic.scope(declaration.scope).parent;
    while let Some(id) = next {
        let scope = file.semantic.scope(id);
        if scope.kind == ScopeKind::Function && file.semantic.symbol_named(id, &name).is_some() {
            return true;
        }
        next = scope.parent;
    }
    false
}
