use seedbed_python::{NodeId, NodeKind};
use seedbed_python_ast::Ast;
use seedbed_python_semantic::{Binding, BindingId, BindingKind, ScopeKind};

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts::{self, Flavor};
use crate::ruff::unused_locals;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNUSED_IMPORT: Rule = Rule {
    name: "unused-import",
    summary: "an import that nothing uses",
    advice: "delete it, or export it with __all__ or `as` with the same name",
    origin: Origin::Ruff("F401"),
    exempt_roles: &[],
    check: Check::File(unused_imports),
};

pub(super) const UNUSED_VARIABLE: Rule = Rule {
    name: "unused-variable",
    summary: "a local variable that is assigned and never used",
    advice: "delete the assignment or name the variable _",
    origin: Origin::Ruff("F841"),
    exempt_roles: &[],
    check: Check::File(unused_variables),
};

pub(super) const UNUSED_ANNOTATION: Rule = Rule {
    name: "unused-annotation",
    summary: "a local variable that is annotated and never used",
    advice: "delete the annotation",
    origin: Origin::Ruff("F842"),
    exempt_roles: &[],
    check: Check::File(unused_annotations),
};

fn unused_imports(file: &FileContext<'_>, found: &mut Diagnostics) {
    let linear = binding_facts::linear(file);
    for id in linear.finals() {
        let binding = file.semantic.binding(*id);
        let scope = file.semantic.scope(binding.written_in).kind;
        if !matches!(binding.kind, BindingKind::Import(_))
            || !matches!(scope, ScopeKind::Module | ScopeKind::Function)
            || linear.is_used(*id)
            || linear.is_declared_elsewhere(binding)
            || binding_facts::flavor(file, binding) == Flavor::Future
            || is_reexport(file.ast, binding.place.node)
        {
            continue;
        }
        if let Some(path) = binding_facts::imported_path(file, binding) {
            let message = format!("`{path}` imported but unused");
            found.push_range(&file.place, binding.range, message);
        }
    }
}

fn is_reexport(ast: &Ast, alias: NodeId) -> bool {
    let NodeKind::Alias(alias) = ast.kind(alias) else {
        return false;
    };
    alias
        .asname
        .is_some_and(|asname| ast.identifier(asname) == ast.identifier(alias.name))
}

fn unused_variables(file: &FileContext<'_>, found: &mut Diagnostics) {
    let linear = binding_facts::linear(file);
    for binding in unused_locals::of(file) {
        if !unused_locals::is_unpacked(file.ast, binding.place.node) {
            report(file, binding, "is assigned to but never used", found);
        }
    }
    for (id, binding) in file.semantic.bindings() {
        if binding.kind == BindingKind::ExceptHandler && !linear.is_used(id) {
            report(file, binding, "is assigned to but never used", found);
        }
    }
}

fn report(file: &FileContext<'_>, binding: &Binding, what: &str, found: &mut Diagnostics) {
    let name = file.semantic.name(binding.name);
    if binding_facts::is_dummy(name) {
        return;
    }
    let message = format!("local variable `{name}` {what}");
    found.push_range(&file.place, binding.range, message);
}

fn unused_annotations(file: &FileContext<'_>, found: &mut Diagnostics) {
    let linear = binding_facts::linear(file);
    for id in linear.finals() {
        if is_unused_annotation(file, *id) {
            report(
                file,
                file.semantic.binding(*id),
                "is annotated but never used",
                found,
            );
        }
    }
}

fn is_unused_annotation(file: &FileContext<'_>, id: BindingId) -> bool {
    let binding = file.semantic.binding(id);
    binding.kind == BindingKind::Declaration
        && matches!(
            file.semantic.scope(binding.written_in).kind,
            ScopeKind::Function | ScopeKind::Lambda
        )
        && !binding_facts::linear(file).is_used(id)
}
