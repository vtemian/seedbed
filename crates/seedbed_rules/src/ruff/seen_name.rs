use std::borrow::Cow;
use std::collections::HashMap;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{
    BindingId, BindingKind, Place, QualifiedName, ReferenceId, Root, ScopeKind, Target,
};

use crate::ruff::sites::Site;
use crate::ruff::{binding_facts, call_arguments};
use crate::run::FileContext;

#[derive(Clone, Copy)]
pub(super) enum When {
    Read,
    Before(Place),
    After(NodeId),
    End,
}

pub(super) fn target(file: &FileContext<'_>, place: Place, name: &str) -> Target {
    binding_facts::linear(file).named((file.semantic, file.ast), place, name)
}

pub(super) fn target_after(file: &FileContext<'_>, place: Place, end: usize, name: &str) -> Target {
    binding_facts::linear(file).named_after((file.semantic, file.ast), (place, end), name)
}

pub(super) fn target_when(
    file: &FileContext<'_>,
    (place, when): (Place, When),
    name: &str,
) -> Target {
    let ast = file.ast;
    match when {
        When::Read => target(file, place, name),
        When::Before(from) => target(file, from, name),
        When::After(statement) => {
            target_after(file, Place::file(statement), ast.range(statement).end, name)
        }
        When::End => {
            let first = ast
                .children(ast.root())
                .next()
                .unwrap_or_else(|| ast.root());
            target_after(file, Place::file(first), usize::MAX, name)
        }
    }
}

pub(super) fn body_start(file: &FileContext<'_>, arguments: Place) -> When {
    let ast = file.semantic.tree(file.ast, arguments);
    let owner = ast.parent(arguments.node).map(|owner| ast.kind(owner));
    let first = match owner {
        Some(NodeKind::Stmt(
            Stmt::FunctionDef { body, .. } | Stmt::AsyncFunctionDef { body, .. },
        )) => ast.list(*body).first(),
        Some(NodeKind::Expr(Expr::Lambda { body, .. })) => Some(body),
        _ => None,
    };
    first.map_or(When::Read, |first| {
        When::Before(Place {
            node: *first,
            ..arguments
        })
    })
}

pub(super) fn reached(file: &FileContext<'_>, name: Place, when: When) -> Option<Target> {
    let ast = file.semantic.tree(file.ast, name);
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(name.node) else {
        return None;
    };
    let linear = binding_facts::linear(file);
    let read = file.semantic.reference_at(name);
    let resolved = read.filter(|read| is_read(file, *read, when));
    match resolved.map(|read| linear.target(read)) {
        Some(target @ (Target::Binding(_) | Target::Builtin | Target::Implicit)) => Some(target),
        Some(Target::Undefined | Target::Starred) | None => {
            Some(target_when(file, (name, when), &ast.identifier(*id)))
        }
    }
}

fn is_read(file: &FileContext<'_>, read: ReferenceId, when: When) -> bool {
    let linear = binding_facts::linear(file);
    let scope = file.semantic.scope(file.semantic.reference(read).scope);
    let is_lazy = scope.kind == ScopeKind::Annotation;
    let is_within = |outer: Option<Place>, inner| {
        !is_lazy && outer.is_none_or(|outer| holds(file, outer, inner))
    };
    match when {
        When::Read | When::End => true,
        When::Before(from) => match file.semantic.reference_at(from) {
            Some(now) => read == now || linear.is_read_before(read, now),
            None => is_within(linear.deferral(read), from),
        },
        When::After(statement) => is_within(linear.deferral(read), Place::file(statement)),
    }
}

fn holds(file: &FileContext<'_>, outer: Place, inner: Place) -> bool {
    let (outer_range, inner_range) = (
        file.semantic.range(file.ast, outer),
        file.semantic.range(file.ast, inner),
    );
    let is_whole = outer_range.start == inner_range.start && outer_range.end == inner_range.end;
    !is_whole && outer_range.start <= inner_range.start && inner_range.end <= outer_range.end
}

pub(super) fn calls(file: &FileContext<'_>, site: Site<'_>, path: &str) -> bool {
    callee(file, site).is_some_and(|name| name.is(path))
}

pub(super) fn callee<'found>(
    file: &'found FileContext<'_>,
    site: Site<'_>,
) -> Option<Cow<'found, QualifiedName>> {
    if site.quoted.is_some() {
        let call = call_arguments::call(site.ast, site.node)?;
        return qualified_name(file, site.place(call.func)).map(Cow::Owned);
    }
    let callees = file.shared.callees.get_or_init(|| callees(file));
    callees.get(&site.node.0).map(Cow::Borrowed)
}

fn callees(file: &FileContext<'_>) -> HashMap<u32, QualifiedName> {
    let calls = file.ast.of_kind(NodeType::Call);
    let named = calls.filter_map(|node| {
        let call = call_arguments::call(file.ast, node)?;
        Some((node.0, qualified_name(file, Place::file(call.func))?))
    });
    named.collect()
}

pub(super) fn is_builtin(file: &FileContext<'_>, place: Place) -> bool {
    reached(file, place, When::Read) == Some(Target::Builtin)
}

pub(super) fn is_any(file: &FileContext<'_>, place: Place, paths: &[&str]) -> bool {
    qualified_name(file, place).is_some_and(|name| paths.contains(&name.path.as_str()))
}

pub(super) fn qualified_name(file: &FileContext<'_>, place: Place) -> Option<QualifiedName> {
    qualified_name_when(file, place, When::Read)
}

pub(super) fn qualified_name_when(
    file: &FileContext<'_>,
    place: Place,
    when: When,
) -> Option<QualifiedName> {
    let ast = file.semantic.tree(file.ast, place);
    let mut attributes = Vec::new();
    let mut head = place;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(head.node) {
        attributes.push(*attr);
        head.node = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(head.node) else {
        return None;
    };
    let mut path = match reached(file, head, when)? {
        Target::Binding(binding) => path_of(file, binding, &ast.identifier(*id))?,
        Target::Builtin => format!(".{}", ast.identifier(*id)),
        Target::Implicit | Target::Undefined | Target::Starred => return None,
    };
    for attribute in attributes.into_iter().rev() {
        path.push('.');
        path.push_str(&ast.identifier(attribute));
    }
    Some(QualifiedName {
        root: Root::Absolute,
        path,
    })
}

fn path_of(file: &FileContext<'_>, binding: BindingId, written: &str) -> Option<String> {
    match file.semantic.binding(binding).kind {
        BindingKind::Import(import) => {
            let name = file.semantic.imported_name(import);
            match name.root {
                Root::Absolute => Some(name.path),
                Root::Relative(level) => absolute(file, level, &name.path),
                Root::Local => None,
            }
        }
        BindingKind::Function | BindingKind::Class => {
            Some(format!("{}.{written}", module_name(file)?))
        }
        BindingKind::Assignment
        | BindingKind::AugmentedAssignment
        | BindingKind::AnnotatedAssignment
        | BindingKind::NamedExpression
        | BindingKind::For
        | BindingKind::With
        | BindingKind::MatchCapture
        | BindingKind::ExceptHandler
        | BindingKind::HandlerEnd
        | BindingKind::Parameter
        | BindingKind::TypeParameter
        | BindingKind::TypeAlias
        | BindingKind::Comprehension
        | BindingKind::Declaration
        | BindingKind::Deletion => None,
    }
}

fn module_name<'file>(file: &FileContext<'file>) -> Option<Cow<'file, str>> {
    let base = file.place.path.rsplit('/').next()?;
    let stem = base.split('.').next()?;
    let Some(module) = file.module.filter(|module| module.is_in_package) else {
        return Some(Cow::Borrowed(stem));
    };
    if stem == "__init__" {
        return Some(Cow::Owned(format!("{}.__init__", module.name)));
    }
    Some(Cow::Borrowed(module.name.as_str()))
}

fn absolute(file: &FileContext<'_>, level: u32, path: &str) -> Option<String> {
    file.module.filter(|module| module.is_in_package)?;
    let module = module_name(file)?;
    let mut parts: Vec<&str> = module.split('.').collect();
    for _ in 0..level {
        parts.pop()?;
    }
    parts.push(path);
    Some(parts.join("."))
}
