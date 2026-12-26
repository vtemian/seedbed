use seedbed_python::{ExceptHandler, Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::star_builtins;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const TRY_EXCEPT_PASS: Rule = Rule {
    name: "try-except-pass",
    summary: "a broad except whose body is only pass",
    advice: "log the exception or catch a narrower one",
    origin: Origin::Ruff("S110"),
    exempt_roles: &[],
    check: Check::File(check_try_except_pass),
};

pub(super) const TRY_EXCEPT_CONTINUE: Rule = Rule {
    name: "try-except-continue",
    summary: "a broad except whose body is only continue",
    advice: "log the exception or catch a narrower one",
    origin: Origin::Ruff("S112"),
    exempt_roles: &[],
    check: Check::File(check_try_except_continue),
};

fn check_try_except_pass(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "`try`-`except`-`pass` detected, consider logging the exception";
    let is_pass = |kind: &NodeKind| matches!(kind, NodeKind::Stmt(Stmt::Pass));
    check_handlers(file, found, (is_pass, message));
}

fn check_try_except_continue(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "`try`-`except`-`continue` detected, consider logging the exception";
    let is_continue = |kind: &NodeKind| matches!(kind, NodeKind::Stmt(Stmt::Continue));
    check_handlers(file, found, (is_continue, message));
}

fn check_handlers(
    file: &FileContext<'_>,
    found: &mut Diagnostics,
    (is_ignoring, message): (fn(&NodeKind) -> bool, &str),
) {
    for site in sites::of_kind(file, NodeType::ExceptHandler) {
        let ast = site.ast;
        let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { type_, body, .. }) =
            ast.kind(site.node)
        else {
            continue;
        };
        let [only] = ast.list(*body) else {
            continue;
        };
        if is_ignoring(ast.kind(*only)) && type_.is_none_or(|caught| is_broad(file, site, caught)) {
            found.push_range(&file.place, site.range(site.node), message.to_owned());
        }
    }
}

fn is_broad(file: &FileContext<'_>, site: Site<'_>, caught: NodeId) -> bool {
    let is_root = |node: NodeId| {
        let is_named = site
            .name(file, node)
            .is_some_and(|name| name.is("builtins.Exception") || name.is("builtins.BaseException"));
        is_named
            || ["Exception", "BaseException"]
                .into_iter()
                .any(|root| star_builtins::is_builtin(file, site, node, root))
    };
    if let NodeKind::Expr(Expr::Tuple { elts, .. }) = site.ast.kind(caught) {
        return site.ast.list(*elts).iter().copied().any(is_root);
    }
    is_root(caught)
}
