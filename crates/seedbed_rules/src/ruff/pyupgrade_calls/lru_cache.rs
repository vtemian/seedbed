use seedbed_python::{NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::{literals, seen_name, target_version};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const LRU_CACHE_WITHOUT_PARAMETERS: Rule = Rule {
    name: "lru-cache-without-parameters",
    summary: "functools.lru_cache() called with nothing",
    advice: "drop the parentheses",
    origin: Origin::Ruff("UP011"),
    exempt_roles: &[],
    check: Check::File(check_empty),
};

pub(super) const LRU_CACHE_WITH_MAXSIZE_NONE: Rule = Rule {
    name: "lru-cache-with-maxsize-none",
    summary: "functools.lru_cache(maxsize=None)",
    advice: "use functools.cache",
    origin: Origin::Ruff("UP033"),
    exempt_roles: &[],
    check: Check::File(check_unbounded),
};

fn check_empty(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 8) {
        return;
    }
    let message = "unnecessary parentheses to `functools.lru_cache`";
    check_decorators(file, (is_empty, message), found);
}

fn check_unbounded(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 9) {
        return;
    }
    let message = "use `@functools.cache` instead of `@functools.lru_cache(maxsize=None)`";
    check_decorators(file, (is_unbounded, message), found);
}

type Wanted = fn(&Ast, Call<'_>) -> bool;

fn is_empty(_: &Ast, call: Call<'_>) -> bool {
    call.args.is_empty() && call.keywords.is_empty()
}

fn is_unbounded(ast: &Ast, call: Call<'_>) -> bool {
    let is_alone = call.args.is_empty() && call.keywords.len() == 1;
    is_alone
        && call
            .keyword("maxsize")
            .is_some_and(|(_, value)| literals::is_none(ast, value))
}

fn check_decorators(
    file: &FileContext<'_>,
    (wanted, message): (Wanted, &str),
    found: &mut Diagnostics,
) {
    let ast = file.ast;
    for function in ast.of_kinds(&[NodeType::FunctionDef, NodeType::AsyncFunctionDef]) {
        for decorator in decorators(ast, function) {
            let Some(call) = call_arguments::call(ast, *decorator) else {
                continue;
            };
            let is_cache = wanted(ast, call)
                && seen_name::qualified_name(file, Place::file(call.func))
                    .is_some_and(|name| name.is("functools.lru_cache"));
            if is_cache {
                let range = TextRange {
                    start: ast.range(call.func).end,
                    end: ast.range(*decorator).end,
                };
                found.push_range(&file.place, range, message.to_owned());
            }
        }
    }
}

fn decorators(ast: &Ast, function: NodeId) -> &[NodeId] {
    let NodeKind::Stmt(
        Stmt::FunctionDef { decorator_list, .. } | Stmt::AsyncFunctionDef { decorator_list, .. },
    ) = ast.kind(function)
    else {
        return &[];
    };
    ast.list(*decorator_list)
}
