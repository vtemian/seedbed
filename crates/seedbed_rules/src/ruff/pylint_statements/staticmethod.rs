use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::method_kind::{self, MethodKind};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const BAD_STATICMETHOD_ARGUMENT: Rule = Rule {
    name: "bad-staticmethod-argument",
    summary: "a static method whose first argument is self or cls",
    advice: "rename the argument or drop the staticmethod decorator",
    origin: Origin::Ruff("PLW0211"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for function in ast.of_kinds(&[NodeType::FunctionDef, NodeType::AsyncFunctionDef]) {
        let Some(first) = first_parameter(ast, function) else {
            continue;
        };
        let NodeKind::Arg(argument) = ast.kind(first) else {
            continue;
        };
        let name = ast.identifier(argument.arg);
        let is_new = ast.function_name(function).as_deref() == Some("__new__");
        if !matches!(name.as_ref(), "self" | "cls") || is_new && name == "cls" {
            continue;
        }
        let kind = method_kind::method_kind(file, function);
        if matches!(kind, Some(MethodKind::Static | MethodKind::New)) {
            let message = format!("first argument of a static method should not be named `{name}`");
            found.push(file, first, message);
        }
    }
}

fn first_parameter(ast: &Ast, function: NodeId) -> Option<NodeId> {
    let NodeKind::Stmt(Stmt::FunctionDef { args, .. } | Stmt::AsyncFunctionDef { args, .. }) =
        ast.kind(function)
    else {
        return None;
    };
    let NodeKind::Arguments(arguments) = ast.kind(*args) else {
        return None;
    };
    let first = ast.list(arguments.posonlyargs).first();
    first.or_else(|| ast.list(arguments.args).first()).copied()
}
