use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Constant, Field};
use seedbed_python_semantic::{BindingKind, Place, Resolution, ScopeKind};

use crate::ruff::target_version;
use crate::ruff::type_checking;
use crate::ruff::typing_places;
use crate::run::FileContext;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Annotation {
    TypingOnly,
    Runtime,
}

pub(super) fn written_at(file: &FileContext<'_>, place: Place) -> NodeId {
    let mut place = place;
    while let Some(quoted) = place.quoted {
        place = file.semantic.quoted_annotation(quoted).place;
    }
    place.node
}

pub(super) fn annotation_of(file: &FileContext<'_>, node: NodeId) -> Option<Annotation> {
    let ast = file.ast;
    let mut child = node;
    while let Some(parent) = ast.parent(child) {
        match (ast.kind(parent), ast.field(child)) {
            (NodeKind::Stmt(Stmt::AnnAssign { .. }), Some(Field::Annotation)) => {
                return Some(of_assignment(file, parent));
            }
            (NodeKind::Arg(_), Some(Field::Annotation)) => {
                let function = ast.enclosing_statement(parent)?;
                return Some(of_signature(file, function, Some(parent)));
            }
            (
                NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. }),
                Some(Field::Returns),
            ) => return Some(of_signature(file, parent, None)),
            (NodeKind::Stmt(_), _) => return None,
            _ => child = parent,
        }
    }
    None
}

fn of_assignment(file: &FileContext<'_>, statement: NodeId) -> Annotation {
    if target_version::defers_annotations(file) {
        return Annotation::TypingOnly;
    }
    let scope = file.semantic.scope_of(Place::file(statement));
    let kind = scope.map(|scope| file.semantic.scope(scope).kind);
    match kind {
        Some(ScopeKind::Module | ScopeKind::Class) => Annotation::Runtime,
        _ => Annotation::TypingOnly,
    }
}

fn of_signature(file: &FileContext<'_>, function: NodeId, arg: Option<NodeId>) -> Annotation {
    let variadic =
        arg.is_some_and(|arg| matches!(file.ast.field(arg), Some(Field::Vararg | Field::Kwarg)));
    if !variadic && is_registered_implementation(file, function) {
        return Annotation::Runtime;
    }
    if target_version::defers_annotations(file) {
        Annotation::TypingOnly
    } else {
        Annotation::Runtime
    }
}

pub(super) fn is_registered_implementation(file: &FileContext<'_>, function: NodeId) -> bool {
    decorators(file, function).any(|decorator| {
        let NodeKind::Expr(seedbed_python::Expr::Attribute { value, attr, .. }) =
            file.ast.kind(decorator)
        else {
            return false;
        };
        file.ast.identifier(*attr) == "register" && is_dispatcher(file, *value)
    })
}

fn is_dispatcher(file: &FileContext<'_>, name: NodeId) -> bool {
    let semantic = file.semantic;
    let Some(reference) = semantic.reference_at(Place::file(name)) else {
        return false;
    };
    let Resolution::Symbol(symbol) = semantic.reference(reference).resolution else {
        return false;
    };
    let bindings = semantic.symbol(symbol).bindings.iter().rev();
    let definition = bindings
        .map(|binding| semantic.binding(*binding))
        .find(|binding| binding.kind == BindingKind::Function);
    definition.is_some_and(|binding| {
        decorators(file, binding.place.node).any(|decorator| {
            typing_places::name_of(file, Place::file(decorator)).is_some_and(|name| {
                name.is("functools.singledispatch") || name.is("functools.singledispatchmethod")
            })
        })
    })
}

fn decorators<'file>(
    file: &FileContext<'file>,
    function: NodeId,
) -> impl Iterator<Item = NodeId> + 'file {
    let ast = file.ast;
    ast.children(function)
        .filter(move |child| ast.field(*child) == Some(Field::DecoratorList))
}

pub(super) fn is_typing_only(file: &FileContext<'_>, place: Place) -> bool {
    let node = written_at(file, place);
    annotation_of(file, node) == Some(Annotation::TypingOnly)
}

pub(super) fn is_typing_context(file: &FileContext<'_>, place: Place) -> bool {
    place.quoted.is_some()
        || annotation_of(file, place.node) == Some(Annotation::TypingOnly)
        || is_lazy_type_expression(file, place.node)
        || type_checking::is_inside(file, place.node)
}

pub(super) fn is_unread_string_annotation(file: &FileContext<'_>, node: NodeId) -> bool {
    if !matches!(file.ast.constant(node), Some(Constant::Text(_))) {
        return false;
    }
    let is_whole = matches!(
        file.ast.field(node),
        Some(Field::Annotation | Field::Returns)
    );
    is_whole && file.semantic.defers_annotations()
        || target_version::is_stub(file) && starts_a_type(file, node)
}

fn starts_a_type(file: &FileContext<'_>, node: NodeId) -> bool {
    let ast = file.ast;
    let is_type = |node| file.semantic.in_type_definition(Place::file(node));
    if !is_type(node) || is_lazy_type_expression(file, node) {
        return false;
    }
    let mut current = node;
    while let Some(parent) = ast.parent(current) {
        let kind = ast.kind(parent);
        if matches!(kind, NodeKind::Stmt(_)) {
            return true;
        }
        let is_base = ast.field(parent) == Some(Field::Bases);
        if !is_base && !matches!(kind, NodeKind::Keyword(_)) && is_type(parent) {
            return false;
        }
        current = parent;
    }
    true
}

pub(super) fn is_deferred_in_stub(file: &FileContext<'_>, node: NodeId) -> bool {
    if !target_version::is_stub(file) {
        return false;
    }
    let mut current = node;
    loop {
        if file.semantic.in_type_definition(Place::file(current)) {
            return true;
        }
        let Some(parent) = file.ast.parent(current) else {
            return false;
        };
        if matches!(file.ast.kind(parent), NodeKind::Stmt(_)) {
            let is_class = matches!(file.ast.kind(parent), NodeKind::Stmt(Stmt::ClassDef { .. }));
            let field = file.ast.field(current);
            return is_class && matches!(field, Some(Field::Bases | Field::Keywords));
        }
        current = parent;
    }
}

pub(super) fn is_lazy_type_expression(file: &FileContext<'_>, node: NodeId) -> bool {
    let mut current = node;
    while let Some(parent) = file.ast.parent(current) {
        if matches!(file.ast.kind(parent), NodeKind::TypeParam(_)) {
            return true;
        }
        if matches!(file.ast.kind(parent), NodeKind::Stmt(_)) {
            return matches!(
                file.ast.kind(parent),
                NodeKind::Stmt(Stmt::TypeAlias { .. })
            ) && file.ast.field(current) == Some(Field::Value);
        }
        current = parent;
    }
    false
}
