use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::decorators;
use crate::ruff::seen_name;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const SINGLEDISPATCH_METHOD: Rule = Rule {
    name: "singledispatch-method",
    summary: "functools.singledispatch on a method",
    advice: "use functools.singledispatchmethod",
    origin: Origin::Ruff("PLE1519"),
    exempt_roles: &[],
    check: Check::File(check_method),
};

pub(super) const SINGLEDISPATCHMETHOD_FUNCTION: Rule = Rule {
    name: "singledispatchmethod-function",
    summary: "functools.singledispatchmethod on a function",
    advice: "use functools.singledispatch",
    origin: Origin::Ruff("PLE1520"),
    exempt_roles: &[],
    check: Check::File(check_function),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Function,
    Method,
    NewMethod,
}

fn check_method(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "`@singledispatch` decorator should not be used on methods";
    check(
        file,
        found,
        ("functools.singledispatch", Kind::Method),
        message,
    );
}

fn check_function(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "`@singledispatchmethod` decorator should not be used on non-method functions";
    let wanted = ("functools.singledispatchmethod", Kind::Function);
    check(file, found, wanted, message);
}

fn check(
    file: &FileContext<'_>,
    found: &mut Diagnostics,
    (path, kind): (&str, Kind),
    message: &str,
) {
    for function in file.ast.functions() {
        let NodeKind::Stmt(
            Stmt::FunctionDef { decorator_list, .. }
            | Stmt::AsyncFunctionDef { decorator_list, .. },
        ) = file.ast.kind(function)
        else {
            continue;
        };
        let decorators = file.ast.list(*decorator_list);
        for decorator in decorators {
            let is_wanted = seen_name::qualified_name(file, Place::file(*decorator))
                .is_some_and(|name| name.is(path));
            if is_wanted && kind_of(file, function, decorators) == kind {
                let range = decorators::with_at(file, *decorator);
                found.push_range(&file.place, range, message.to_owned());
            }
        }
    }
}

fn kind_of(file: &FileContext<'_>, function: NodeId, decorators: &[NodeId]) -> Kind {
    let Some(class) = file.ast.enclosing_class(function) else {
        return Kind::Function;
    };
    let is_nearest = file
        .ast
        .enclosing_function(function)
        .is_none_or(|outer| file.ast.position(outer) < file.ast.position(class));
    if !is_nearest {
        return Kind::Function;
    }
    let is_marked = decorators
        .iter()
        .any(|decorator| is_marker(file, *decorator));
    if !is_marked && file.ast.function_name(function).as_deref() == Some("__new__") {
        return Kind::NewMethod;
    }
    Kind::Method
}

fn is_marker(file: &FileContext<'_>, decorator: NodeId) -> bool {
    let called = call_arguments::call(file.ast, decorator).map_or(decorator, |call| call.func);
    seen_name::qualified_name(file, Place::file(called)).is_some_and(|name| {
        [
            ".staticmethod",
            "builtins.staticmethod",
            ".classmethod",
            "builtins.classmethod",
            "abc.abstractstaticmethod",
            "abc.abstractclassmethod",
        ]
        .iter()
        .any(|path| name.is(path))
    })
}
