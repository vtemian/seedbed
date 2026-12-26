use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_semantic::{Binding, BindingKind, Place, QualifiedName, Reference};

use crate::ruff::call_arguments;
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
    let reference = file.semantic.reference_at(site.place(head))?;
    let value = assigned_value(file, file.semantic.reference(reference))?;
    let call = call_arguments::call(file.ast, value)?;
    let mut name = file
        .semantic
        .qualified_name(file.ast, Place::file(call.func))?;
    for attr in tail.iter().rev() {
        name.path.push('.');
        name.path.push_str(&ast.identifier(*attr));
    }
    Some(name)
}

fn assigned_value(file: &FileContext<'_>, reference: &Reference) -> Option<NodeId> {
    let reaching = file.semantic.reaching(reference);
    let latest = reaching
        .bindings
        .iter()
        .map(|id| file.semantic.binding(*id))
        .filter(|binding| is_before(binding, reference))
        .max_by_key(|binding| binding.range.start)?;
    if latest.kind == BindingKind::Deletion || latest.place.quoted.is_some() {
        return None;
    }
    let statement = file.ast.enclosing_statement(latest.place.node)?;
    let kind = file.ast.kind(statement);
    if let NodeKind::Stmt(Stmt::Assign { value, .. }) = kind {
        return Some(*value);
    }
    if let NodeKind::Stmt(Stmt::AnnAssign { value, .. }) = kind {
        return *value;
    }
    None
}

fn is_before(binding: &Binding, reference: &Reference) -> bool {
    let is_earlier = binding.range.start < reference.range.start;
    if binding.written_in != binding.scope {
        return binding.written_in == reference.scope && is_earlier;
    }
    binding.scope != reference.scope || is_earlier
}
