use std::collections::HashMap;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{BindingId, BindingKind};

use crate::diagnostic::Diagnostics;
use crate::ruff::assigned_call;
use crate::ruff::binding_facts;
use crate::ruff::call_arguments;
use crate::ruff::ruff_collections::names;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ASYNCIO_DANGLING_TASK: Rule = Rule {
    name: "asyncio-dangling-task",
    summary: "an asyncio task whose reference is not kept",
    advice: "keep the task in a variable or a collection",
    origin: Origin::Ruff("RUF006"),
    exempt_roles: &[],
    check: Check::File(check),
};

const LOOPS: [&str; 3] = [
    "asyncio.get_event_loop",
    "asyncio.get_running_loop",
    "asyncio.new_event_loop",
];

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let source = file.ast.source();
    if !source.contains("create_task") && !source.contains("ensure_future") {
        return;
    }
    let mut kept = HashMap::new();
    for site in sites::of_kind(file, NodeType::Call) {
        if !is_task(file, site) {
            continue;
        }
        let parent = site.ast.parent(site.node);
        let Some(parent) = parent.filter(|_| site.quoted.is_none()) else {
            continue;
        };
        let kind = site.ast.kind(parent);
        if matches!(kind, NodeKind::Stmt(Stmt::Expr { .. })) {
            report(file, site.node, found);
        } else if is_single_assignment(file, parent) {
            kept.insert(parent.0, site.node);
        }
    }
    if !kept.is_empty() {
        check_bindings(file, &kept, found);
    }
}

fn is_single_assignment(file: &FileContext<'_>, statement: NodeId) -> bool {
    let kind = file.ast.kind(statement);
    if let NodeKind::Stmt(Stmt::Assign { targets, .. }) = kind {
        return file.ast.list(*targets).len() == 1;
    }
    matches!(kind, NodeKind::Stmt(Stmt::AnnAssign { .. }))
}

fn is_task(file: &FileContext<'_>, site: Site<'_>) -> bool {
    let Some(call) = call_arguments::call(site.ast, site.node) else {
        return false;
    };
    if names::resolved(file, site.place(call.func))
        .is_some_and(|name| name.is("asyncio.create_task") || name.is("asyncio.ensure_future"))
    {
        return true;
    }
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = site.ast.kind(call.func) else {
        return false;
    };
    site.ast.identifier(*attr) == "create_task"
        && matches!(site.ast.kind(*value), NodeKind::Expr(Expr::Name { .. }))
        && assigned_call::name_of(file, site, *value)
            .is_some_and(|name| LOOPS.iter().any(|path| name.is(path)))
}

fn report(file: &FileContext<'_>, call: NodeId, found: &mut Diagnostics) {
    let message = "keep a reference to the task, or it may be garbage collected".to_owned();
    found.push(file, call, message);
}

fn check_bindings(file: &FileContext<'_>, kept: &HashMap<u32, NodeId>, found: &mut Diagnostics) {
    let linear = binding_facts::linear(file);
    let is_dangling = |id: BindingId| {
        let binding = file.semantic.binding(id);
        !linear.is_used(id)
            && !linear.is_declared_elsewhere(binding)
            && matches!(
                binding.kind,
                BindingKind::Assignment
                    | BindingKind::AugmentedAssignment
                    | BindingKind::AnnotatedAssignment
            )
    };
    for last in linear.finals().iter().filter(|last| is_dangling(**last)) {
        let mut next = Some(*last);
        while let Some(id) = next {
            if is_dangling(id)
                && let Some(call) = task_of(file, kept, id)
            {
                report(file, call, found);
            }
            next = linear.previous(id);
        }
    }
}

fn task_of(file: &FileContext<'_>, kept: &HashMap<u32, NodeId>, id: BindingId) -> Option<NodeId> {
    let binding = file.semantic.binding(id);
    if binding.place.quoted.is_some() {
        return None;
    }
    let statement = file.ast.enclosing_statement(binding.place.node)?;
    kept.get(&statement.0).copied()
}
