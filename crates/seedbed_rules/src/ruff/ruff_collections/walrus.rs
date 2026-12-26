use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_semantic::{BindingId, BindingKind, Linear, Target};
use std::collections::HashMap;

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ASSIGNMENT_IN_ASSERT: Rule = Rule {
    name: "assignment-in-assert",
    summary: "a walrus in an assert used outside it",
    advice: "assign before the assert",
    origin: Origin::Ruff("RUF018"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let semantic = file.semantic;
    let mut wanted = Vec::new();
    for (id, binding) in semantic.bindings() {
        if binding.kind != BindingKind::NamedExpression || binding.place.quoted.is_some() {
            continue;
        }
        if !is_in_assert(file, binding.place.node) {
            continue;
        }
        wanted.push(id);
    }
    if wanted.is_empty() {
        return;
    }
    let linear = binding_facts::linear(file);
    let outside = read_outside(file, linear);
    let mut earliest = HashMap::new();
    for id in wanted {
        let node = semantic.binding(id).place.node;
        let Some(parent) = file.ast.parent(node) else {
            continue;
        };
        let end = file.ast.range(parent).end;
        let is_read = outside.contains_key(&id)
            || previous(file, linear, id).is_some_and(|previous| {
                earliest_read(file, (linear, &outside), (previous, &mut earliest))
                    .is_some_and(|start| start < end)
            });
        if is_read {
            let message = "an assignment in an assert is lost under -O".to_owned();
            found.push(file, parent, message);
        }
    }
}

fn read_outside(file: &FileContext<'_>, linear: &Linear) -> HashMap<BindingId, usize> {
    let read = file.semantic.references().filter_map(|(id, reference)| {
        let is_outside =
            reference.place.quoted.is_some() || !is_in_assert(file, reference.place.node);
        match linear.target(id) {
            Target::Binding(binding) if is_outside => Some((binding, reference.range.start)),
            Target::Binding(_)
            | Target::Implicit
            | Target::Builtin
            | Target::Undefined
            | Target::Starred => None,
        }
    });
    let exported = linear
        .exported()
        .iter()
        .filter_map(|export| match export.target {
            Target::Binding(binding) => Some((binding, export.range.start)),
            Target::Implicit | Target::Builtin | Target::Undefined | Target::Starred => None,
        });
    let annotated = linear
        .annotation_reads()
        .iter()
        .filter_map(|(binding, id)| {
            let reference = file.semantic.reference(*id);
            let is_outside =
                reference.place.quoted.is_some() || !is_in_assert(file, reference.place.node);
            is_outside.then_some((*binding, reference.range.start))
        });
    let mut earliest = HashMap::new();
    for (binding, start) in read.chain(annotated).chain(exported) {
        let found = earliest.entry(binding).or_insert(start);
        *found = start.min(*found);
    }
    earliest
}

fn previous(file: &FileContext<'_>, linear: &Linear, id: BindingId) -> Option<BindingId> {
    linear
        .previous(id)
        .filter(|previous| !file.semantic.binding(*previous).kind.unbinds())
}

fn earliest_read(
    file: &FileContext<'_>,
    (linear, outside): (&Linear, &HashMap<BindingId, usize>),
    (last, seen): (BindingId, &mut HashMap<BindingId, Option<usize>>),
) -> Option<usize> {
    let mut walked = Vec::new();
    let mut next = Some(last);
    let mut earliest = None;
    while let Some(id) = next {
        if let Some(known) = seen.get(&id) {
            earliest = *known;
            break;
        }
        walked.push(id);
        next = previous(file, linear, id);
    }
    for id in walked.into_iter().rev() {
        let own = outside.get(&id).copied();
        earliest = own.into_iter().chain(earliest).min();
        seen.insert(id, earliest);
    }
    earliest
}

fn is_in_assert(file: &FileContext<'_>, node: NodeId) -> bool {
    file.ast.enclosing_statement(node).is_some_and(|statement| {
        matches!(
            file.ast.kind(statement),
            NodeKind::Stmt(Stmt::Assert { .. })
        )
    })
}
