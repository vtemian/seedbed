use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::{BindingKind, Place};

use crate::diagnostic::Diagnostics;
use crate::ruff::class_bases;
use crate::ruff::if_chain;
use crate::ruff::returns_and_pie::function::{self, Surveys};
use crate::ruff::seen_name::{self, When};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const NEVER_RETURN: &[&str] = &[
    ".exit",
    "builtins.exit",
    "sys.exit",
    "_thread.exit",
    "pytest.exit",
    ".quit",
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

fn never_returns(file: &FileContext<'_>, function: NodeId, value: NodeId) -> bool {
    let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(value) else {
        return false;
    };
    let is_among = |node: NodeId, paths: &[&str]| {
        seen_name::qualified_name_when(file, Place::file(node), When::After(function))
            .is_some_and(|name| paths.contains(&name.path.as_str()))
    };
    is_among(*func, NEVER_RETURN)
        || annotation_of(file, function, *func).is_some_and(|node| is_among(node, NEVER_TYPES))
}

fn annotation_of(file: &FileContext<'_>, function: NodeId, func: NodeId) -> Option<NodeId> {
    let binding = class_bases::attribute(file, Place::file(func), When::After(function))?;
    let NodeKind::Stmt(Stmt::FunctionDef { returns, .. } | Stmt::AsyncFunctionDef { returns, .. }) =
        file.ast.kind(binding.place.node)
    else {
        return None;
    };
    returns.filter(|_| binding.kind == BindingKind::Function)
}
