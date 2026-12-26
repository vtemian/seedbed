use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_semantic::{BindingKind, Place, QualifiedName};

use crate::ruff::call_arguments;
use crate::ruff::reached_binding;
use crate::ruff::seen_name;
use crate::ruff::sites::Site;
use crate::run::FileContext;

pub(super) fn name_of(
    file: &FileContext<'_>,
    site: Site<'_>,
    expression: NodeId,
) -> Option<QualifiedName> {
    let ast = site.ast;
    let mut head = expression;
    let mut tail = Vec::new();
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(head) {
        tail.push(*attr);
        head = *value;
    }
    let value = assigned_value(file, site.place(head))?;
    let call = call_arguments::call(file.ast, value)?;
    let mut name = seen_name::qualified_name(file, Place::file(call.func))?;
    for attr in tail.iter().rev() {
        name.path.push('.');
        name.path.push_str(&ast.identifier(*attr));
    }
    Some(name)
}

fn assigned_value(file: &FileContext<'_>, name: Place) -> Option<NodeId> {
    let binding = file
        .semantic
        .binding(reached_binding::resolve(file, name)?.id);
    if binding.kind == BindingKind::Deletion || binding.place.quoted.is_some() {
        return None;
    }
    let statement = file.ast.enclosing_statement(binding.place.node)?;
    let kind = file.ast.kind(statement);
    if let NodeKind::Stmt(Stmt::Assign { value, .. }) = kind {
        return Some(*value);
    }
    if let NodeKind::Stmt(Stmt::AnnAssign { value, .. }) = kind {
        return *value;
    }
    None
}
