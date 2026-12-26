use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::Field;
use seedbed_python_semantic::{Binding, BindingKind, Place};

use crate::ruff::binding_facts::{self, Flavor};
use crate::ruff::python_type::{self, PythonType, Resolved};
use crate::ruff::reached_binding;
use crate::ruff::resolved_names;
use crate::ruff::seen_name::{self, When};
use crate::run::FileContext;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Wanted {
    Bytes,
    Dict,
    Int,
    List,
    Str,
    Tuple,
}

impl Wanted {
    fn atom(self) -> PythonType {
        match self {
            Self::Dict => PythonType::Dict,
            Self::Bytes => PythonType::Bytes,
            Self::Int => PythonType::Integer,
            Self::List => PythonType::List,
            Self::Str => PythonType::String,
            Self::Tuple => PythonType::Tuple,
        }
    }

    fn annotations(self) -> &'static [&'static str] {
        match self {
            Self::Dict => &["typing.Dict", "typing_extensions.Dict", "_typeshed.Dict"],
            Self::List => &["typing.List", "typing_extensions.List", "_typeshed.List"],
            Self::Tuple => &["typing.Tuple", "typing_extensions.Tuple", "_typeshed.Tuple"],
            Self::Bytes | Self::Int | Self::Str => &[],
        }
    }

    fn builtin(self) -> &'static str {
        match self {
            Self::Dict => "dict",
            Self::Bytes => "bytes",
            Self::Int => "int",
            Self::List => "list",
            Self::Str => "str",
            Self::Tuple => "tuple",
        }
    }
}

pub(super) fn names(file: &FileContext<'_>, place: Place, wanted: Wanted) -> bool {
    reached_binding::resolve(file, place)
        .is_some_and(|found| is_of(file, place, file.semantic.binding(found.id), wanted))
}

pub(super) fn only_names(file: &FileContext<'_>, place: Place, wanted: Wanted) -> bool {
    reached_binding::only(file, place)
        .is_some_and(|id| is_of(file, place, file.semantic.binding(id), wanted))
}

pub(super) fn only_value(file: &FileContext<'_>, place: Place) -> Option<NodeId> {
    let id = reached_binding::only(file, place)?;
    value_of(file, file.semantic.binding(id))
}

pub(super) fn value_of(file: &FileContext<'_>, binding: &Binding) -> Option<NodeId> {
    if is_untyped(file, binding) {
        return None;
    }
    match binding.kind {
        BindingKind::NamedExpression => walrus_value(file, binding),
        BindingKind::Assignment | BindingKind::AnnotatedAssignment => assigned(file, binding),
        BindingKind::With => entered(file, binding),
        BindingKind::Parameter
        | BindingKind::TypeParameter
        | BindingKind::Function
        | BindingKind::Class
        | BindingKind::TypeAlias
        | BindingKind::Import(_)
        | BindingKind::AugmentedAssignment
        | BindingKind::Declaration
        | BindingKind::For
        | BindingKind::Comprehension
        | BindingKind::MatchCapture
        | BindingKind::ExceptHandler
        | BindingKind::HandlerEnd
        | BindingKind::Deletion => None,
    }
}

fn is_untyped(file: &FileContext<'_>, binding: &Binding) -> bool {
    binding.place.quoted.is_some() || binding_facts::flavor(file, binding) == Flavor::Export
}

#[derive(Clone, Copy)]
struct Sought<'context, 'file> {
    file: &'context FileContext<'file>,
    wanted: Wanted,
    place: Place,
}

pub(super) fn is_of(
    file: &FileContext<'_>,
    place: Place,
    binding: &Binding,
    wanted: Wanted,
) -> bool {
    is_sought(
        Sought {
            file,
            wanted,
            place,
        },
        binding,
    )
}

fn is_sought(sought: Sought<'_, '_>, binding: &Binding) -> bool {
    let Sought { file, wanted, .. } = sought;
    if is_untyped(file, binding) {
        return false;
    }
    let annotation = match binding.kind {
        BindingKind::Parameter => {
            if packed(file, binding.place.node) == Some(wanted) {
                return true;
            }
            parameter_annotation(file, binding.place.node)
        }
        BindingKind::Function => returns(file, binding.place.node),
        BindingKind::AnnotatedAssignment | BindingKind::Declaration => declared(file, binding),
        BindingKind::Assignment
        | BindingKind::With
        | BindingKind::NamedExpression
        | BindingKind::TypeParameter
        | BindingKind::Class
        | BindingKind::TypeAlias
        | BindingKind::Import(_)
        | BindingKind::AugmentedAssignment
        | BindingKind::For
        | BindingKind::Comprehension
        | BindingKind::MatchCapture
        | BindingKind::ExceptHandler
        | BindingKind::HandlerEnd
        | BindingKind::Deletion => {
            return value_of(file, binding).is_some_and(|value| initializes(sought, value));
        }
    };
    annotation.is_some_and(|annotation| annotates(sought, annotation))
}

fn initializes(sought: Sought<'_, '_>, value: NodeId) -> bool {
    let Sought { file, wanted, .. } = sought;
    if let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(value) {
        return names_any(sought, *func, &[]);
    }
    python_type::of(file.ast, value) == Resolved::Atom(wanted.atom())
}

fn annotates(sought: Sought<'_, '_>, annotation: NodeId) -> bool {
    let base =
        if let NodeKind::Expr(Expr::Subscript { value, .. }) = sought.file.ast.kind(annotation) {
            *value
        } else {
            annotation
        };
    names_any(sought, base, sought.wanted.annotations())
}

fn names_any(sought: Sought<'_, '_>, node: NodeId, paths: &[&str]) -> bool {
    let Sought {
        file,
        wanted,
        place,
    } = sought;
    let when = When::Before(place);
    let read = Place::file(node);
    resolved_names::is_builtin_when(file, (read, when), wanted.builtin())
        || !paths.is_empty()
            && seen_name::qualified_name_when(file, read, when)
                .is_some_and(|name| paths.iter().any(|path| name.is(path)))
}

fn packed(file: &FileContext<'_>, parameter: NodeId) -> Option<Wanted> {
    let owner = file.ast.parent(file.ast.parent(parameter)?)?;
    if let NodeKind::Expr(_) = file.ast.kind(owner) {
        return None;
    }
    match file.ast.field(parameter) {
        Some(Field::Kwarg) => Some(Wanted::Dict),
        Some(Field::Vararg) => Some(Wanted::Tuple),
        Some(_) | None => None,
    }
}

fn parameter_annotation(file: &FileContext<'_>, node: NodeId) -> Option<NodeId> {
    if matches!(file.ast.field(node), Some(Field::Vararg | Field::Kwarg)) {
        return None;
    }
    let NodeKind::Arg(parameter) = file.ast.kind(node) else {
        return None;
    };
    parameter.annotation
}

fn returns(file: &FileContext<'_>, node: NodeId) -> Option<NodeId> {
    let NodeKind::Stmt(Stmt::FunctionDef { returns, .. } | Stmt::AsyncFunctionDef { returns, .. }) =
        file.ast.kind(node)
    else {
        return None;
    };
    *returns
}

fn declared(file: &FileContext<'_>, binding: &Binding) -> Option<NodeId> {
    let statement = file.ast.enclosing_statement(binding.place.node)?;
    let NodeKind::Stmt(Stmt::AnnAssign { annotation, .. }) = file.ast.kind(statement) else {
        return None;
    };
    Some(*annotation)
}

fn assigned(file: &FileContext<'_>, binding: &Binding) -> Option<NodeId> {
    let statement = file.ast.enclosing_statement(binding.place.node)?;
    let kind = file.ast.kind(statement);
    if let NodeKind::Stmt(Stmt::AnnAssign { target, value, .. }) = kind {
        return matched(file, binding, (*target, (*value)?));
    }
    let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = kind else {
        return None;
    };
    file.ast
        .list(*targets)
        .iter()
        .find_map(|target| matched(file, binding, (*target, *value)))
}

fn entered(file: &FileContext<'_>, binding: &Binding) -> Option<NodeId> {
    let statement = file.ast.enclosing_statement(binding.place.node)?;
    let NodeKind::Stmt(Stmt::With { items, .. } | Stmt::AsyncWith { items, .. }) =
        file.ast.kind(statement)
    else {
        return None;
    };
    file.ast.list(*items).iter().find_map(|item| {
        let NodeKind::WithItem(item) = file.ast.kind(*item) else {
            return None;
        };
        matched(file, binding, (item.optional_vars?, item.context_expr))
    })
}

fn walrus_value(file: &FileContext<'_>, binding: &Binding) -> Option<NodeId> {
    let parent = file.ast.parent(binding.place.node)?;
    let NodeKind::Expr(Expr::NamedExpr { target, value }) = file.ast.kind(parent) else {
        return None;
    };
    matched(file, binding, (*target, *value))
}

fn matched(file: &FileContext<'_>, binding: &Binding, pair: (NodeId, NodeId)) -> Option<NodeId> {
    let mut waiting = vec![pair];
    while let Some((target, value)) = waiting.pop() {
        let kind = file.ast.kind(target);
        if matches!(kind, NodeKind::Expr(Expr::Name { .. }))
            && file.ast.range(target).start == binding.range.start
        {
            return Some(value);
        }
        if let NodeKind::Expr(Expr::Tuple { elts, .. } | Expr::List { elts, .. }) = kind {
            let targets = file.ast.list(*elts).iter().copied();
            let values = unpacked(file, value).iter().copied();
            let mut pairs: Vec<(NodeId, NodeId)> = targets.zip(values).collect();
            pairs.reverse();
            waiting.extend(pairs);
        }
    }
    None
}

fn unpacked<'file>(file: &FileContext<'file>, value: NodeId) -> &'file [NodeId] {
    if let NodeKind::Expr(Expr::Tuple { elts, .. } | Expr::List { elts, .. } | Expr::Set { elts }) =
        file.ast.kind(value)
    {
        return file.ast.list(*elts);
    }
    &[]
}
