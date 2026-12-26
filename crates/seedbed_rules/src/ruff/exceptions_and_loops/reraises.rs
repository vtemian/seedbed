use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::Ast;

use super::statements::{self, Handler};
use crate::diagnostic::Diagnostics;
use crate::ruff::side_effects;
use crate::ruff::sites::Site;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const VERBOSE_RAISE: Rule = Rule {
    name: "verbose-raise",
    summary: "a caught exception is raised again by its name",
    advice: "use a bare raise",
    origin: Origin::Ruff("TRY201"),
    exempt_roles: &[],
    check: Check::File(check_verbose_raise),
};

pub(super) const USELESS_TRY_EXCEPT: Rule = Rule {
    name: "useless-try-except",
    summary: "every handler only raises the error again",
    advice: "remove the try and let the error propagate",
    origin: Origin::Ruff("TRY203"),
    exempt_roles: &[],
    check: Check::File(check_useless),
};

pub(super) const TRY_CONSIDER_ELSE: Rule = Rule {
    name: "try-consider-else",
    summary: "a return at the end of a try body",
    advice: "move the return into an else block",
    origin: Origin::Ruff("TRY300"),
    exempt_roles: &[],
    check: Check::File(check_consider_else),
};

fn check_verbose_raise(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, parts) in statements::tries(file) {
        for handler in parts.handlers {
            let Some(handler) = statements::handler_parts(site.ast, *handler) else {
                continue;
            };
            check_names(file, (site, handler), found);
        }
    }
}

fn check_names(
    file: &FileContext<'_>,
    (site, handler): (Site<'_>, Handler<'_>),
    found: &mut Diagnostics,
) {
    let ast = site.ast;
    let Some(name) = handler.name else {
        return;
    };
    let name = ast.identifier(name);
    for raise in raises_in(ast, handler.body) {
        let NodeKind::Stmt(Stmt::Raise {
            exc: Some(exc),
            cause: None,
        }) = ast.kind(raise)
        else {
            continue;
        };
        if is_name(ast, *exc, &name) {
            let message = "use `raise` without specifying the exception name";
            found.push_range(&file.place, site.range(*exc), message.to_owned());
        }
    }
}

fn raises_in(ast: &Ast, body: &[NodeId]) -> Vec<NodeId> {
    let mut raises = Vec::new();
    let mut waiting = body.to_vec();
    while let Some(node) = waiting.pop() {
        if let Some(parts) = statements::try_parts(ast, node) {
            for child in parts.body.iter().chain(parts.finalbody) {
                waiting.extend(statements::nested(ast, *child));
            }
        } else if matches!(ast.kind(node), NodeKind::Stmt(Stmt::Raise { .. })) {
            raises.push(node);
        } else {
            waiting.extend(statements::nested(ast, node));
        }
    }
    raises
}

fn is_name(ast: &Ast, node: NodeId, name: &str) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == name)
}

fn check_useless(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, parts) in statements::tries(file) {
        if !parts
            .handlers
            .iter()
            .all(|handler| only_raises_again(site.ast, *handler))
        {
            continue;
        }
        for handler in parts.handlers {
            let message = "remove the exception handler, the error is immediately re-raised";
            found.push_range(&file.place, site.range(*handler), message.to_owned());
        }
    }
}

fn only_raises_again(ast: &Ast, handler: NodeId) -> bool {
    let Some(handler) = statements::handler_parts(ast, handler) else {
        return false;
    };
    let Some(NodeKind::Stmt(Stmt::Raise { exc, cause: None })) =
        handler.body.first().map(|first| ast.kind(*first))
    else {
        return false;
    };
    let Some(exc) = exc else {
        return true;
    };
    handler
        .name
        .is_some_and(|name| is_name(ast, *exc, &ast.identifier(name)))
}

fn check_consider_else(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, parts) in statements::tries(file) {
        if parts.body.len() < 2 || !parts.orelse.is_empty() || parts.handlers.is_empty() {
            continue;
        }
        let Some(last) = parts.body.last() else {
            continue;
        };
        let NodeKind::Stmt(Stmt::Return { value }) = site.ast.kind(*last) else {
            continue;
        };
        if value.is_none_or(|value| !side_effects::contains_effect_at(file, site.place(value))) {
            let message = "consider moving this statement to an `else` block";
            found.push_range(&file.place, site.range(*last), message.to_owned());
        }
    }
}
