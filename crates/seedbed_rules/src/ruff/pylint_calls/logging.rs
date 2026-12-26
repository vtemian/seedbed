use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{BindingKind, Root, Target};

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::{call_arguments, constant_values, percent_format, seen_name};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const TOO_FEW_ARGS: Rule = Rule {
    name: "logging-too-few-args",
    summary: "a logging call with fewer arguments than its format string",
    advice: "pass one argument for each placeholder",
    origin: Origin::Ruff("PLE1206"),
    exempt_roles: &[],
    check: Check::File(check_too_few),
};

pub(super) const TOO_MANY_ARGS: Rule = Rule {
    name: "logging-too-many-args",
    summary: "a logging call with more arguments than its format string",
    advice: "remove the extra arguments or add placeholders",
    origin: Origin::Ruff("PLE1205"),
    exempt_roles: &[],
    check: Check::File(check_too_many),
};

const LEVELS: [&str; 7] = [
    "debug",
    "critical",
    "error",
    "exception",
    "info",
    "warn",
    "warning",
];

#[derive(Clone, Copy)]
struct Counts {
    wanted: usize,
    given: usize,
    keywords: usize,
}

fn check_too_few(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(
        file,
        found,
        "not enough arguments for `logging` format string",
        |counts| counts.given > 0 && counts.keywords == 0 && counts.wanted > counts.given,
    );
}

fn check_too_many(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(
        file,
        found,
        "too many arguments for `logging` format string",
        |counts| counts.wanted < counts.given,
    );
}

fn check(
    file: &FileContext<'_>,
    found: &mut Diagnostics,
    message: &str,
    is_wrong: fn(Counts) -> bool,
) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some((func, counts)) = read(site) else {
            continue;
        };
        if is_wrong(counts) && is_logging_call(file, site, func) {
            found.push_range(&file.place, site.range(func), message.to_owned());
        }
    }
}

fn read(site: Site<'_>) -> Option<(NodeId, Counts)> {
    let call = call_arguments::call(site.ast, site.node)?;
    let has_level = if let NodeKind::Expr(Expr::Attribute { attr, .. }) = site.ast.kind(call.func) {
        LEVELS.contains(&&*site.ast.identifier(*attr))
    } else {
        matches!(site.ast.kind(call.func), NodeKind::Expr(Expr::Name { .. }))
    };
    if !has_level {
        return None;
    }
    let message = constant_values::text(site.ast, call.positional(0)?)?;
    let is_starred = call
        .args
        .iter()
        .any(|node| matches!(site.ast.kind(*node), NodeKind::Expr(Expr::Starred { .. })));
    let is_unpacked = call.keywords.iter().any(|node| {
        matches!(
            call_arguments::keyword_parts(site.ast, *node),
            Some((None, _))
        )
    });
    if is_starred || is_unpacked {
        return None;
    }
    let summary = percent_format::summary(&message).ok()?;
    if summary.starred || !summary.keys.is_empty() {
        return None;
    }
    let counts = Counts {
        wanted: summary.positional,
        given: call.args.len() - 1,
        keywords: call.keywords.len(),
    };
    Some((call.func, counts))
}

fn is_logging_call(file: &FileContext<'_>, site: Site<'_>, func: NodeId) -> bool {
    if let NodeKind::Expr(Expr::Attribute { value, .. }) = site.ast.kind(func) {
        return is_logger(file, site, *value);
    }
    seen_name::qualified_name(file, site.place(func)).is_some_and(|name| {
        name.root == Root::Absolute
            && name
                .path
                .strip_prefix("logging.")
                .is_some_and(|level| LEVELS.contains(&level))
    })
}

fn is_logger(file: &FileContext<'_>, site: Site<'_>, value: NodeId) -> bool {
    if let NodeKind::Expr(Expr::Call { func, .. }) = site.ast.kind(value) {
        return seen_name::qualified_name(file, site.place(*func))
            .is_some_and(|name| name.is("logging.getLogger") || name.is("logging.Logger"));
    }
    let mut head = value;
    let mut last = None;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = site.ast.kind(head) {
        last = last.or(Some(*attr));
        head = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = site.ast.kind(head) else {
        return false;
    };
    let tail = site.ast.identifier(last.unwrap_or(*id));
    let head = site.place(head);
    let kind = match seen_name::reached(file, head, head) {
        Some(Target::Binding(id)) => file.semantic.binding(id).kind,
        Some(Target::Builtin) => return false,
        Some(Target::Implicit | Target::Undefined | Target::Starred) | None => {
            return is_logger_name(&tail);
        }
    };
    if matches!(kind, BindingKind::Import(_)) {
        return seen_name::qualified_name(file, site.place(value))
            .is_some_and(|name| name.is("logging") || name.is("flask.current_app.logger"));
    }
    !matches!(kind, BindingKind::Function | BindingKind::Class) && is_logger_name(&tail)
}

fn is_logger_name(name: &str) -> bool {
    name.starts_with("log")
        || name.starts_with("LOG")
        || ["logger", "logging", "LOGGER", "LOGGING"]
            .iter()
            .any(|ending| name.ends_with(ending))
}
