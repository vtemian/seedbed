use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::seen_name;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MISPLACED_BARE_RAISE: Rule = Rule {
    name: "misplaced-bare-raise",
    summary: "a bare raise outside an exception handler",
    advice: "name the exception to raise, or move the raise into an except block",
    origin: Origin::Ruff("PLE0704"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for raise in file.ast.of_kind(NodeType::Raise) {
        let is_bare = matches!(
            file.ast.kind(raise),
            NodeKind::Stmt(Stmt::Raise { exc: None, .. })
        );
        if is_bare && !is_in_handler(file, raise) && !is_in_exit_method(file, raise) {
            let message = "bare `raise` statement is not inside an exception handler";
            found.push(file, raise, message.to_owned());
        }
    }
}

fn is_in_handler(file: &FileContext<'_>, node: NodeId) -> bool {
    let mut next = file.ast.parent(node);
    while let Some(parent) = next {
        let kind = file.ast.kind(parent);
        if matches!(kind, NodeKind::ExceptHandler(_)) {
            return true;
        }
        if matches!(
            kind,
            NodeKind::Stmt(
                Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. } | Stmt::ClassDef { .. }
            )
        ) {
            return false;
        }
        next = file.ast.parent(parent);
    }
    false
}

fn is_in_exit_method(file: &FileContext<'_>, raise: NodeId) -> bool {
    let Some(function) = file.ast.enclosing_function(raise) else {
        return false;
    };
    if file.ast.function_name(function).as_deref() != Some("__exit__") {
        return false;
    }
    let Some(class) = file.ast.enclosing_class(function) else {
        return false;
    };
    let is_method = file
        .ast
        .enclosing_function(function)
        .is_none_or(|outer| file.ast.position(outer) < file.ast.position(class));
    let is_nearest = file
        .ast
        .enclosing_class(raise)
        .is_none_or(|inner| inner.0 == class.0);
    is_method && is_nearest && !is_class_level(file, function)
}

fn is_class_level(file: &FileContext<'_>, function: NodeId) -> bool {
    let NodeKind::Stmt(
        Stmt::FunctionDef { decorator_list, .. } | Stmt::AsyncFunctionDef { decorator_list, .. },
    ) = file.ast.kind(function)
    else {
        return false;
    };
    file.ast.list(*decorator_list).iter().any(|decorator| {
        let called =
            call_arguments::call(file.ast, *decorator).map_or(*decorator, |call| call.func);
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
    })
}
