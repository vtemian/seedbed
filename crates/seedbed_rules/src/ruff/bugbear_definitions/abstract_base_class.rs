use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Constant, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::{seen_name, target_version, typing_places};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const ABSTRACT: [&str; 4] = [
    "abc.abstractmethod",
    "abc.abstractclassmethod",
    "abc.abstractstaticmethod",
    "abc.abstractproperty",
];

pub(super) const ABSTRACT_BASE_CLASS_WITHOUT_ABSTRACT_METHOD: Rule = Rule {
    name: "abstract-base-class-without-abstract-method",
    summary: "an abstract base class with no abstract method or property",
    advice: "decorate a method with @abstractmethod or drop the ABC base",
    origin: Origin::Ruff("B024"),
    exempt_roles: &[],
    check: Check::File(check_class),
};

pub(super) const EMPTY_METHOD_WITHOUT_ABSTRACT_DECORATOR: Rule = Rule {
    name: "empty-method-without-abstract-decorator",
    summary: "an empty method of an abstract base class with no abstract decorator",
    advice: "decorate it with @abstractmethod or give it a body",
    origin: Origin::Ruff("B027"),
    exempt_roles: &[],
    check: Check::File(check_methods),
};

struct AbstractClass<'file> {
    name: seedbed_python::TextRange,
    body: &'file [NodeId],
}

fn abstract_classes<'run>(
    file: &'run FileContext<'run>,
) -> impl Iterator<Item = AbstractClass<'run>> {
    let skipped = target_version::is_stub(file);
    let ast = file.ast;
    ast.of_kind(NodeType::ClassDef)
        .filter(move |_| !skipped)
        .filter_map(move |node| {
            let NodeKind::Stmt(Stmt::ClassDef {
                name,
                bases,
                keywords,
                body,
                ..
            }) = ast.kind(node)
            else {
                return None;
            };
            let bases = ast.list(*bases);
            let keywords = ast.list(*keywords);
            if bases.len() + keywords.len() != 1 {
                return None;
            }
            let is_abstract = bases
                .iter()
                .any(|base| seen_name::is_any(file, Place::file(*base), &["abc.ABC"]))
                || keywords.iter().any(|keyword| {
                    call_arguments::keyword_parts(ast, *keyword).is_some_and(|(arg, value)| {
                        arg.is_some_and(|arg| ast.identifier(arg) == "metaclass")
                            && seen_name::is_any(file, Place::file(value), &["abc.ABCMeta"])
                    })
                });
            is_abstract.then_some(AbstractClass {
                name: *name,
                body: ast.list(*body),
            })
        })
}

struct Method<'file> {
    node: NodeId,
    name: seedbed_python::TextRange,
    body: &'file [NodeId],
    decorators: &'file [NodeId],
}

fn method<'file>(file: &FileContext<'file>, node: NodeId) -> Option<Method<'file>> {
    let ast = file.ast;
    let NodeKind::Stmt(
        Stmt::FunctionDef {
            name,
            body,
            decorator_list,
            ..
        }
        | Stmt::AsyncFunctionDef {
            name,
            body,
            decorator_list,
            ..
        },
    ) = ast.kind(node)
    else {
        return None;
    };
    Some(Method {
        node,
        name: *name,
        body: ast.list(*body),
        decorators: ast.list(*decorator_list),
    })
}

fn has_abstract_decorator(file: &FileContext<'_>, method: &Method<'_>) -> bool {
    method.decorators.iter().any(|decorator| {
        ABSTRACT
            .iter()
            .any(|path| seen_name::is_any(file, Place::file(*decorator), &[path]))
    })
}

fn check_class(file: &FileContext<'_>, found: &mut Diagnostics) {
    for class in abstract_classes(file) {
        let has_abstract = class.body.iter().any(|statement| {
            matches!(
                file.ast.kind(*statement),
                NodeKind::Stmt(Stmt::AnnAssign { value: None, .. })
            ) || method(file, *statement)
                .is_some_and(|method| has_abstract_decorator(file, &method))
        });
        if !has_abstract {
            let name = file.ast.identifier(class.name);
            let message = format!("`{name}` is an abstract base class with no abstract methods");
            found.push_range(&file.place, class.name, message);
        }
    }
}

fn check_methods(file: &FileContext<'_>, found: &mut Diagnostics) {
    for class in abstract_classes(file) {
        for method in class.body.iter().filter_map(|node| method(file, *node)) {
            if !is_empty(file, method.body)
                || has_abstract_decorator(file, &method)
                || is_overload(file, &method)
            {
                continue;
            }
            let start = file.ast.statement_start(method.node);
            let end = file.ast.range(method.node).end;
            let class_name = file.ast.identifier(class.name);
            let name = file.ast.identifier(method.name);
            let message =
                format!("`{class_name}.{name}` is an empty method with no abstract decorator");
            let range = seedbed_python::TextRange { start, end };
            found.push_range(&file.place, range, message);
        }
    }
}

fn is_overload(file: &FileContext<'_>, method: &Method<'_>) -> bool {
    method
        .decorators
        .iter()
        .any(|decorator| typing_places::is_typing(file, Place::file(*decorator), "overload"))
}

fn is_empty(file: &FileContext<'_>, body: &[NodeId]) -> bool {
    body.iter().all(|statement| {
        let kind = file.ast.kind(*statement);
        matches!(kind, NodeKind::Stmt(Stmt::Pass))
            || matches!(
                kind,
                NodeKind::Stmt(Stmt::Expr { value }) if is_text_or_ellipsis(file, *value)
            )
    })
}

fn is_text_or_ellipsis(file: &FileContext<'_>, value: NodeId) -> bool {
    matches!(file.ast.kind(value), NodeKind::Expr(Expr::Constant { .. }))
        && matches!(
            file.ast.constant(value),
            Some(Constant::Text(_) | Constant::Ellipsis)
        )
}
