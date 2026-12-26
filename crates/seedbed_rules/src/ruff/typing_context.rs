use seedbed_python::{Expr, NodeId, NodeKind, NodeList, Stmt};
use seedbed_python_ast::Ast;
use seedbed_python_semantic::{Place, ScopeKind};

use crate::ruff::{annotation_context, binding_facts, target_version, type_checking};
use crate::run::FileContext;

#[derive(Clone, Copy)]
pub(super) struct TypingContext {
    deferred: bool,
}

impl TypingContext {
    pub(super) fn new(file: &FileContext<'_>) -> Self {
        Self {
            deferred: target_version::defers_annotations(file),
        }
    }

    pub(super) fn holds(self, file: &FileContext<'_>, node: NodeId) -> bool {
        let mut child = node;
        let mut below = node;
        while let Some(parent) = file.ast.parent(child) {
            if self.is_typing_edge(file, (parent, child), below) {
                return true;
            }
            below = child;
            child = parent;
        }
        false
    }

    fn is_typing_edge(
        self,
        file: &FileContext<'_>,
        (parent, child): (NodeId, NodeId),
        below: NodeId,
    ) -> bool {
        match file.ast.kind(parent) {
            NodeKind::Stmt(Stmt::If { body, .. }) => {
                holds_node(file.ast, *body, child) && type_checking::is_guard(file, parent)
            }
            NodeKind::Stmt(Stmt::AnnAssign { annotation, .. }) => {
                annotation.0 == child.0 && self.is_typing_variable(file, parent, (child, below))
            }
            NodeKind::Stmt(
                Stmt::FunctionDef { returns, .. } | Stmt::AsyncFunctionDef { returns, .. },
            ) => {
                returns.is_some_and(|returns| returns.0 == child.0)
                    && self.deferred
                    && !annotation_context::is_registered_implementation(file, parent)
            }
            NodeKind::Arg(arg) => {
                arg.annotation.is_some_and(|found| found.0 == child.0)
                    && self.is_typing_parameter(file, parent)
            }
            NodeKind::Stmt(Stmt::TypeAlias { value, .. }) => value.0 == child.0,
            NodeKind::TypeParam(_) => true,
            NodeKind::Mod(_)
            | NodeKind::Stmt(_)
            | NodeKind::Expr(_)
            | NodeKind::Comprehension(_)
            | NodeKind::ExceptHandler(_)
            | NodeKind::Arguments(_)
            | NodeKind::Keyword(_)
            | NodeKind::Alias(_)
            | NodeKind::WithItem(_)
            | NodeKind::MatchCase(_)
            | NodeKind::Pattern(_)
            | NodeKind::TypeIgnore(_) => false,
        }
    }

    fn is_typing_parameter(self, file: &FileContext<'_>, parameter: NodeId) -> bool {
        if !self.deferred {
            return false;
        }
        let arguments = file.ast.parent(parameter);
        let Some(function) = arguments.and_then(|arguments| file.ast.parent(arguments)) else {
            return true;
        };
        let is_variadic = arguments.is_some_and(|arguments| {
            matches!(
                file.ast.kind(arguments),
                NodeKind::Arguments(found)
                    if [found.vararg, found.kwarg].iter().flatten().any(|at| at.0 == parameter.0)
            )
        });
        is_variadic || !annotation_context::is_registered_implementation(file, function)
    }

    fn is_typing_variable(
        self,
        file: &FileContext<'_>,
        statement: NodeId,
        (annotation, below): (NodeId, NodeId),
    ) -> bool {
        let Some(scope) = file.semantic.scope_of(Place::file(statement)) else {
            return false;
        };
        let scope = file.semantic.scope(scope);
        let is_evaluated = matches!(scope.kind, ScopeKind::Module | ScopeKind::Class);
        if !self.deferred && is_evaluated {
            return false;
        }
        if scope.kind != ScopeKind::Class || !is_dataclass_field(file, scope.place.node, annotation)
        {
            return true;
        }
        matches!(
            file.ast.kind(annotation),
            NodeKind::Expr(Expr::Subscript { slice, .. }) if slice.0 == below.0
        )
    }
}

fn holds_node(ast: &Ast, list: NodeList, node: NodeId) -> bool {
    ast.list(list).iter().any(|found| found.0 == node.0)
}

fn is_dataclass_field(file: &FileContext<'_>, class: NodeId, annotation: NodeId) -> bool {
    let NodeKind::Stmt(Stmt::ClassDef { decorator_list, .. }) = file.ast.kind(class) else {
        return false;
    };
    let is_dataclass = file.ast.list(*decorator_list).iter().any(|decorator| {
        file.semantic
            .qualified_name(file.ast, Place::file(callable(file.ast, *decorator)))
            .is_some_and(|name| name.is("dataclasses.dataclass"))
    });
    if !is_dataclass || !is_bound_before(file, annotation) {
        return false;
    }
    let head = if let NodeKind::Expr(Expr::Subscript { value, .. }) = file.ast.kind(annotation) {
        *value
    } else {
        annotation
    };
    binding_facts::is_typing(file, head, "ClassVar")
        || file
            .semantic
            .qualified_name(file.ast, Place::file(head))
            .is_some_and(|name| name.is("dataclasses.InitVar") || name.is("dataclasses.KW_ONLY"))
}

fn is_bound_before(file: &FileContext<'_>, annotation: NodeId) -> bool {
    let mut head = annotation;
    while let NodeKind::Expr(Expr::Subscript { value, .. } | Expr::Attribute { value, .. }) =
        file.ast.kind(head)
    {
        head = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(head) else {
        return false;
    };
    let module = file.semantic.module_scope();
    let Some(symbol) = file
        .semantic
        .symbol_named(module, &file.ast.identifier(*id))
    else {
        return true;
    };
    let start = file.ast.range(annotation).start;
    file.semantic
        .symbol(symbol)
        .bindings
        .iter()
        .any(|binding| file.semantic.binding(*binding).range.start < start)
}

pub(super) fn decorators(ast: &Ast, definition: NodeId) -> &[NodeId] {
    let NodeKind::Stmt(
        Stmt::FunctionDef { decorator_list, .. }
        | Stmt::AsyncFunctionDef { decorator_list, .. }
        | Stmt::ClassDef { decorator_list, .. },
    ) = ast.kind(definition)
    else {
        return &[];
    };
    ast.list(*decorator_list)
}

pub(super) fn callable(ast: &Ast, expression: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(expression) {
        *func
    } else {
        expression
    }
}
