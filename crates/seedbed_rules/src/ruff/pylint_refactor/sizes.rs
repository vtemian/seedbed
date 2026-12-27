use seedbed_project::Role;

use seedbed_python::{Arguments, Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::measures;
use crate::message::Message;
use crate::ruff::binding_facts;
use crate::ruff::pylint_refactor::names;
use crate::ruff::seen_name;
use crate::ruff::target_version;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const TOO_MANY_ARGUMENTS: Rule = Rule {
    name: "too-many-arguments",
    summary: "a function with more than 5 parameters",
    advice: "take fewer parameters or group them",
    origin: Origin::Ruff("PLR0913"),
    exempt_roles: &[],
    check: Check::File(check_too_many_arguments),
};

pub(super) const TOO_MANY_POSITIONAL_ARGUMENTS: Rule = Rule {
    name: "too-many-positional-arguments",
    summary: "a function with more than 5 positional parameters",
    advice: "make parameters keyword-only",
    origin: Origin::Ruff("PLR0917"),
    exempt_roles: &[],
    check: Check::File(check_too_many_positional_arguments),
};

pub(super) const TOO_MANY_BRANCHES: Rule = Rule {
    name: "too-many-branches",
    summary: "a function with more than 4 branches",
    advice: "split the function",
    origin: Origin::Ruff("PLR0912"),
    exempt_roles: &[],
    check: Check::File(check_too_many_branches),
};

pub(super) const TOO_MANY_RETURN_STATEMENTS: Rule = Rule {
    name: "too-many-return-statements",
    summary: "a function with more than 4 return statements",
    advice: "split the function",
    origin: Origin::Ruff("PLR0911"),
    exempt_roles: &[],
    check: Check::File(check_too_many_return_statements),
};

pub(super) const TOO_MANY_STATEMENTS: Rule = Rule {
    name: "too-many-statements",
    summary: "a function with more than 15 statements",
    advice: "split the function",
    origin: Origin::Ruff("PLR0915"),
    exempt_roles: &[Role::Test],
    check: Check::File(check_too_many_statements),
};

const MAX_ARGUMENTS: usize = 5;

struct Function<'file> {
    node: NodeId,
    name: TextRange,
    args: &'file NodeKind,
    decorators: &'file [NodeId],
}

fn read<'file>(file: &FileContext<'file>, node: NodeId) -> Option<Function<'file>> {
    let NodeKind::Stmt(
        Stmt::FunctionDef {
            name,
            args,
            decorator_list,
            ..
        }
        | Stmt::AsyncFunctionDef {
            name,
            args,
            decorator_list,
            ..
        },
    ) = file.ast.kind(node)
    else {
        return None;
    };
    Some(Function {
        node,
        name: *name,
        args: file.ast.kind(*args),
        decorators: file.ast.list(*decorator_list),
    })
}

fn check_too_many_arguments(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_parameters(file, found, true);
}

fn check_too_many_positional_arguments(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_parameters(file, found, false);
}

fn check_parameters(file: &FileContext<'_>, found: &mut Diagnostics, keyword_only: bool) {
    if target_version::is_stub(file) {
        return;
    }
    let functions = names::functions(file.ast).filter_map(|node| read(file, node));
    for function in functions {
        let mut count = counted(file, &function, keyword_only);
        if count <= MAX_ARGUMENTS || is_declared_elsewhere(file, &function) {
            continue;
        }
        count -= usize::from(takes_receiver(file, &function));
        if count <= MAX_ARGUMENTS {
            continue;
        }
        let kind = if keyword_only {
            "arguments"
        } else {
            "positional arguments"
        };
        let message = too_many(
            &format!("{kind} in function definition"),
            count,
            MAX_ARGUMENTS,
        );
        found.push_range(&file.place, function.name, message);
    }
}

fn counted(file: &FileContext<'_>, function: &Function<'_>, keyword_only: bool) -> usize {
    let NodeKind::Arguments(Arguments {
        posonlyargs,
        args,
        kwonlyargs,
        ..
    }) = function.args
    else {
        return 0;
    };
    let keywords = if keyword_only {
        file.ast.list(*kwonlyargs)
    } else {
        &[]
    };
    let positional = file
        .ast
        .list(*posonlyargs)
        .iter()
        .chain(file.ast.list(*args));
    let all = positional.chain(keywords);
    all.filter(|node| {
        let NodeKind::Arg(argument) = file.ast.kind(**node) else {
            return false;
        };
        !binding_facts::is_dummy(&file.ast.identifier(argument.arg))
    })
    .count()
}

fn is_declared_elsewhere(file: &FileContext<'_>, function: &Function<'_>) -> bool {
    function.decorators.iter().any(|decorator| {
        seen_name::qualified_name(file, Place::file(*decorator)).is_some_and(|name| {
            name.path.rsplit_once('.').is_some_and(|(module, member)| {
                matches!(module, "typing" | "typing_extensions" | "_typeshed")
                    && matches!(member, "override" | "overload")
            })
        })
    })
}

fn takes_receiver(file: &FileContext<'_>, function: &Function<'_>) -> bool {
    in_class(file, function.node) && !is_static_method(file, function.decorators)
}

fn in_class(file: &FileContext<'_>, node: NodeId) -> bool {
    let mut parent = file.ast.parent(node);
    while let Some(node) = parent {
        if file.ast.opens_scope(node) {
            return matches!(file.ast.kind(node), NodeKind::Stmt(Stmt::ClassDef { .. }));
        }
        parent = file.ast.parent(node);
    }
    false
}

fn is_static_method(file: &FileContext<'_>, decorators: &[NodeId]) -> bool {
    decorators.iter().any(|decorator| {
        let callable = names::callable(file.ast, *decorator);
        if !matches!(
            file.ast.kind(callable),
            NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
        ) {
            return false;
        }
        seen_name::is_any(
            file,
            Place::file(callable),
            &[
                ".staticmethod",
                "builtins.staticmethod",
                "abc.abstractstaticmethod",
            ],
        )
    })
}

fn check_too_many_branches(file: &FileContext<'_>, found: &mut Diagnostics) {
    for function in names::functions(file.ast).filter_map(|node| read(file, node)) {
        let count = measures::branches(file.ast, function.node);
        let limit = measures::MAX_BRANCHES;
        if count > limit {
            let message = too_many("branches", count, limit);
            found.push_range(&file.place, function.name, message);
        }
    }
}

fn check_too_many_return_statements(file: &FileContext<'_>, found: &mut Diagnostics) {
    let limit = measures::MAX_RETURNS;
    for function in names::functions(file.ast).filter_map(|node| read(file, node)) {
        let text = file.ast.text(file.ast.range(function.node));
        if text.match_indices("return").nth(limit).is_none() {
            continue;
        }
        let count = measures::returns(file.ast, function.node).len();
        if count > limit {
            let message = too_many("return statements", count, limit);
            found.push_range(&file.place, function.name, message);
        }
    }
}

fn check_too_many_statements(file: &FileContext<'_>, found: &mut Diagnostics) {
    for function in names::functions(file.ast).filter_map(|node| read(file, node)) {
        let count = measures::statements(file.ast, function.node);
        let limit = measures::MAX_STATEMENTS;
        if count > limit {
            let message = too_many("statements", count, limit);
            found.push_range(&file.place, function.name, message);
        }
    }
}

fn too_many(what: &str, count: usize, limit: usize) -> Message {
    Message::from(format!("too many {what} ("))
        .above_maximum(count)
        .text(&format!(" > {limit})"))
}
