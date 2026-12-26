use seedbed_python::{ExceptHandler, Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{QualifiedName, Root};

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::{call_arguments, seen_name, target_version};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const OS_ERROR_ALIAS: Rule = Rule {
    name: "os-error-alias",
    summary: "an alias of OSError",
    advice: "use OSError",
    origin: Origin::Ruff("UP024"),
    exempt_roles: &[],
    check: Check::File(check_os),
};

pub(super) const TIMEOUT_ERROR_ALIAS: Rule = Rule {
    name: "timeout-error-alias",
    summary: "an alias of TimeoutError",
    advice: "use TimeoutError",
    origin: Origin::Ruff("UP041"),
    exempt_roles: &[],
    check: Check::File(check_timeout),
};

#[derive(Clone, Copy)]
struct Aliases {
    holds: fn(&FileContext<'_>, &QualifiedName) -> bool,
    message: &'static str,
}

fn check_os(file: &FileContext<'_>, found: &mut Diagnostics) {
    let aliases = Aliases {
        holds: is_os_error,
        message: "replace aliased errors with `OSError`",
    };
    check(file, aliases, found);
}

fn check_timeout(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 10) {
        return;
    }
    let aliases = Aliases {
        holds: is_timeout_error,
        message: "replace aliased errors with `TimeoutError`",
    };
    check(file, aliases, found);
}

fn is_os_error(_: &FileContext<'_>, name: &QualifiedName) -> bool {
    let Some((module, member)) = name.path.split_once('.') else {
        return false;
    };
    let is_alias = match module {
        "" | "builtins" => matches!(member, "EnvironmentError" | "IOError" | "WindowsError"),
        "mmap" | "resource" | "select" | "socket" | "os" => member == "error",
        _ => false,
    };
    name.root == Root::Absolute && is_alias
}

fn is_timeout_error(file: &FileContext<'_>, name: &QualifiedName) -> bool {
    name.is("socket.timeout")
        || (name.is("asyncio.TimeoutError") && target_version::targets(file, 11))
}

fn check(file: &FileContext<'_>, aliases: Aliases, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        let callee = seen_name::callee(file, site);
        if callee.is_some_and(|name| (aliases.holds)(file, &name)) {
            found.push_range(
                &file.place,
                site.range(call.func),
                aliases.message.to_owned(),
            );
        }
    }
    for site in sites::of_kind(file, NodeType::Raise) {
        if let NodeKind::Stmt(Stmt::Raise { exc: Some(exc), .. }) = site.ast.kind(site.node)
            && is_written_alias(file, (site, *exc), aliases)
        {
            found.push_range(&file.place, site.range(*exc), aliases.message.to_owned());
        }
    }
    for site in sites::of_kind(file, NodeType::ExceptHandler) {
        check_handler(file, site, aliases, found);
    }
}

fn check_handler(
    file: &FileContext<'_>,
    site: Site<'_>,
    aliases: Aliases,
    found: &mut Diagnostics,
) {
    let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler {
        type_: Some(caught),
        ..
    }) = site.ast.kind(site.node)
    else {
        return;
    };
    let elements = if let NodeKind::Expr(Expr::Tuple { elts, .. }) = site.ast.kind(*caught) {
        site.ast.list(*elts)
    } else {
        std::slice::from_ref(caught)
    };
    let is_found = elements
        .iter()
        .any(|element| is_written_alias(file, (site, *element), aliases));
    if is_found {
        found.push_range(&file.place, site.range(*caught), aliases.message.to_owned());
    }
}

fn is_written_alias(
    file: &FileContext<'_>,
    (site, node): (Site<'_>, NodeId),
    aliases: Aliases,
) -> bool {
    let is_dotted = matches!(
        site.ast.kind(node),
        NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
    );
    is_dotted
        && seen_name::qualified_name(file, site.place(node))
            .is_some_and(|name| (aliases.holds)(file, &name))
}
