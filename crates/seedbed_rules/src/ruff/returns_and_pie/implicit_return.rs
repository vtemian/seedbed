use std::borrow::Cow;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::{
    Binding, BindingId, BindingKind, Import, Place, Runs, ScopeId, ScopeKind,
};

use crate::diagnostic::Diagnostics;
use crate::ruff::if_chain;
use crate::ruff::returns_and_pie::function::{self, Surveys};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const NEVER_RETURN: &[&str] = &[
    "builtins.exit",
    "sys.exit",
    "_thread.exit",
    "pytest.exit",
    "builtins.quit",
    "os._exit",
    "os.abort",
    "posix._exit",
    "posix.abort",
    "_winapi.ExitProcess",
    "pytest.fail",
    "pytest.skip",
    "pytest.xfail",
    "typing.assert_never",
    "_typeshed.assert_never",
    "typing_extensions.assert_never",
];

const NEVER_TYPES: &[&str] = &[
    "typing.NoReturn",
    "typing.Never",
    "_typeshed.NoReturn",
    "_typeshed.Never",
    "typing_extensions.NoReturn",
    "typing_extensions.Never",
];

pub(super) const IMPLICIT_RETURN: Rule = Rule {
    name: "implicit-return",
    summary: "a function that returns values can run off its end",
    advice: "end it with an explicit return",
    origin: Origin::Ruff("RET503"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    let mut surveys = Surveys::default();
    for node in ast.of_kinds(&[NodeType::FunctionDef, NodeType::AsyncFunctionDef]) {
        let Some(last) = function::body_of(ast, node).last() else {
            continue;
        };
        if surveys.of(ast, node).is_some_and(|facts| facts.has_result)
            && falls_through(file, node, *last)
        {
            let range = TextRange {
                start: ast.statement_start(node),
                end: ast.range(node).end,
            };
            let message = "missing explicit return at the end of the function".to_owned();
            found.push_range(&file.place, range, message);
        }
    }
}

fn falls_through(file: &FileContext<'_>, function: NodeId, last: NodeId) -> bool {
    let ast = file.ast;
    let mut waiting = vec![last];
    while let Some(node) = waiting.pop() {
        let NodeKind::Stmt(statement) = ast.kind(node) else {
            return true;
        };
        match statement {
            Stmt::If { body, orelse, .. } => {
                let otherwise = ast.list(*orelse);
                match otherwise {
                    [] => return true,
                    [next] if if_chain::is_elif(ast, *next) => waiting.push(*next),
                    _ => waiting.extend(otherwise.last()),
                }
                waiting.extend(ast.list(*body).last());
            }
            Stmt::Assert { test, .. } if is_bool(ast, *test, false) => {}
            Stmt::While { test, .. } if is_bool(ast, *test, true) => {}
            Stmt::For { orelse, .. }
            | Stmt::AsyncFor { orelse, .. }
            | Stmt::While { orelse, .. } => match ast.list(*orelse).last() {
                Some(end) => waiting.push(*end),
                None => return true,
            },
            Stmt::Match { cases, .. } => waiting.extend(case_ends(ast, ast.list(*cases))),
            Stmt::With { body, .. } | Stmt::AsyncWith { body, .. } => {
                waiting.extend(ast.list(*body).last());
            }
            Stmt::Return { .. } | Stmt::Raise { .. } | Stmt::Try { .. } | Stmt::TryStar { .. } => {}
            Stmt::Expr { value } if never_returns(file, function, *value) => {}
            Stmt::Expr { .. }
            | Stmt::Assert { .. }
            | Stmt::FunctionDef { .. }
            | Stmt::AsyncFunctionDef { .. }
            | Stmt::ClassDef { .. }
            | Stmt::Delete { .. }
            | Stmt::Assign { .. }
            | Stmt::TypeAlias { .. }
            | Stmt::AugAssign { .. }
            | Stmt::AnnAssign { .. }
            | Stmt::Import { .. }
            | Stmt::ImportFrom { .. }
            | Stmt::Global { .. }
            | Stmt::Nonlocal { .. }
            | Stmt::Pass
            | Stmt::Break
            | Stmt::Continue => return true,
        }
    }
    false
}

fn case_ends<'ast>(ast: &'ast Ast, cases: &'ast [NodeId]) -> impl Iterator<Item = &'ast NodeId> {
    cases.iter().filter_map(|case| {
        let NodeKind::MatchCase(case) = ast.kind(*case) else {
            return None;
        };
        ast.list(case.body).last()
    })
}

fn is_bool(ast: &Ast, node: NodeId, wanted: bool) -> bool {
    matches!(ast.constant(node), Some(Constant::Bool(value)) if value == wanted)
}

struct Written<'ast> {
    head: Cow<'ast, str>,
    attributes: Vec<Cow<'ast, str>>,
}

fn written(ast: &Ast, mut node: NodeId) -> Option<Written<'_>> {
    let mut attributes = Vec::new();
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(node) {
        attributes.push(ast.identifier(*attr));
        node = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) else {
        return None;
    };
    attributes.reverse();
    Some(Written {
        head: ast.identifier(*id),
        attributes,
    })
}

fn path_of(
    file: &FileContext<'_>,
    binding: Option<BindingId>,
    name: &Written<'_>,
) -> Option<String> {
    let mut path = match binding {
        Some(binding) => {
            let BindingKind::Import(id) = file.semantic.binding(binding).kind else {
                return None;
            };
            imported(file.semantic.import(id))?
        }
        None if seedbed_python_semantic::is_builtin(&name.head) => {
            format!("builtins.{}", name.head)
        }
        None => return None,
    };
    for attribute in &name.attributes {
        path.push('.');
        path.push_str(attribute);
    }
    Some(path)
}

fn never_returns(file: &FileContext<'_>, function: NodeId, value: NodeId) -> bool {
    let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(value) else {
        return false;
    };
    let Some(name) = written(file.ast, *func) else {
        return false;
    };
    let binding = outer_binding(file, function, &name.head);
    if path_of(file, binding, &name).is_some_and(|path| NEVER_RETURN.contains(&path.as_str())) {
        return true;
    }
    binding.is_some_and(|binding| annotated_never(file, (function, binding), &name.attributes))
}

fn imported(import: &Import) -> Option<String> {
    match import {
        Import::Module {
            path,
            renamed: true,
        } => Some(path.clone()),
        Import::Module {
            path,
            renamed: false,
        } => path.split('.').next().map(str::to_owned),
        Import::Member {
            level: 0,
            module: Some(module),
            name,
        } => Some(format!("{module}.{name}")),
        Import::Member { .. } => None,
    }
}

fn outer_binding(file: &FileContext<'_>, function: NodeId, name: &str) -> Option<BindingId> {
    let semantic = file.semantic;
    let end = file.ast.range(function).end;
    let start = semantic.scope_of(Place::file(function))?;
    let mut next = Some(start);
    let mut is_finished = false;
    while let Some(id) = next {
        let scope = semantic.scope(id);
        if id == start || scope.kind != ScopeKind::Class {
            let limit = (!is_finished).then_some(end);
            let found = latest(file, id, name, limit);
            if found.is_some() {
                return found;
            }
        }
        is_finished |= scope.kind.runs() == Runs::Later;
        next = scope.parent;
    }
    None
}

fn latest(
    file: &FileContext<'_>,
    scope: ScopeId,
    name: &str,
    limit: Option<usize>,
) -> Option<BindingId> {
    let semantic = file.semantic;
    let symbol = semantic.symbol(semantic.symbol_named(scope, name)?);
    symbol
        .bindings
        .iter()
        .copied()
        .filter(|id| {
            let binding = semantic.binding(*id);
            binding.kind.holds_a_value()
                && limit.is_none_or(|end| {
                    binding.range.start < end && !is_open_class(file.ast, binding, end)
                })
        })
        .max_by_key(|id| semantic.binding(*id).range.start)
}

fn is_open_class(ast: &Ast, binding: &Binding, end: usize) -> bool {
    binding.kind == BindingKind::Class && ast.range(binding.place.node).end >= end
}

fn annotated_never(
    file: &FileContext<'_>,
    (function, binding): (NodeId, BindingId),
    attributes: &[Cow<'_, str>],
) -> bool {
    let (ast, semantic) = (file.ast, file.semantic);
    let mut binding = semantic.binding(binding);
    for attribute in attributes {
        if binding.kind != BindingKind::Class {
            return false;
        }
        let NodeKind::Stmt(Stmt::ClassDef { body, .. }) = ast.kind(binding.place.node) else {
            return false;
        };
        let Some(scope) = ast
            .list(*body)
            .first()
            .and_then(|first| semantic.scope_of(Place::file(*first)))
        else {
            return false;
        };
        let Some(member) = latest(file, scope, attribute, None) else {
            return false;
        };
        binding = semantic.binding(member);
    }
    let NodeKind::Stmt(
        Stmt::FunctionDef {
            returns: Some(returns),
            ..
        }
        | Stmt::AsyncFunctionDef {
            returns: Some(returns),
            ..
        },
    ) = ast.kind(binding.place.node)
    else {
        return false;
    };
    let Some(name) = written(ast, *returns).filter(|_| binding.kind == BindingKind::Function)
    else {
        return false;
    };
    let found = outer_binding(file, function, &name.head);
    path_of(file, found, &name).is_some_and(|path| NEVER_TYPES.contains(&path.as_str()))
}
