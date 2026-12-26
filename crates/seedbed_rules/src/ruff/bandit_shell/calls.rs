use seedbed_python::{Expr, NodeId, NodeKind, TextRange, TokenKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::sites::{self, Site};
use crate::ruff::{constant_values, seen_module, seen_name};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const PARAMIKO_CALL: Rule = Rule {
    name: "paramiko-call",
    summary: "a command run through paramiko",
    advice: "check that the inputs are sanitized",
    origin: Origin::Ruff("S601"),
    exempt_roles: &[],
    check: Check::File(paramiko),
};

pub(super) const DJANGO_EXTRA: Rule = Rule {
    name: "django-extra",
    summary: "Django extra with arguments that are not literals",
    advice: "use the query API or literal arguments",
    origin: Origin::Ruff("S610"),
    exempt_roles: &[],
    check: Check::File(django_extra),
};

pub(super) const DJANGO_RAW_SQL: Rule = Rule {
    name: "django-raw-sql",
    summary: "RawSQL with a query that is not a literal",
    advice: "use the query API or a literal query",
    origin: Origin::Ruff("S611"),
    exempt_roles: &[],
    check: Check::File(django_raw_sql),
};

pub(super) const LOGGING_CONFIG_LISTEN: Rule = Rule {
    name: "logging-config-insecure-listen",
    summary: "logging.config.listen without verification",
    advice: "pass a verify callable or drop the listener",
    origin: Origin::Ruff("S612"),
    exempt_roles: &[],
    check: Check::File(logging_listen),
};

fn calls<'file>(file: &FileContext<'file>, site: Site<'file>, path: &str) -> bool {
    seen_name::callee(file, site).is_some_and(|name| name.is(path))
}

fn paramiko(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        if !calls(file, site, "paramiko.exec_command") {
            continue;
        }
        if let Some(call) = call_arguments::call(site.ast, site.node) {
            let message = "possible shell injection through a paramiko call".to_owned();
            found.push_range(&file.place, site.range(call.func), message);
        }
    }
}

fn django_extra(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        let NodeKind::Expr(Expr::Attribute { attr, .. }) = site.ast.kind(call.func) else {
            continue;
        };
        if site.ast.identifier(*attr) == "extra" && is_insecure_extra(site.ast, call) {
            let message = "Django `extra` can lead to SQL injection".to_owned();
            found.push_range(&file.place, arguments_range(site, call), message);
        }
    }
}

fn arguments_range(site: Site<'_>, call: Call<'_>) -> TextRange {
    let whole = site.range(site.node);
    if site.quoted.is_some() {
        return whole;
    }
    let after_function = site.ast.range(call.func).end;
    let tokens = site.ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < after_function);
    let opening = tokens
        .iter()
        .skip(first)
        .find(|token| matches!(token.kind, TokenKind::Lpar));
    TextRange {
        start: opening.map_or(whole.start, |token| token.range.start),
        end: whole.end,
    }
}

fn is_insecure_extra(ast: &Ast, call: Call<'_>) -> bool {
    let is_text = |node: NodeId| constant_values::text(ast, node).is_some();
    let has_unsafe_select = call.argument("select", 0).is_some_and(|select| {
        let NodeKind::Expr(Expr::Dict { keys, values }) = ast.kind(select) else {
            return true;
        };
        let keys = ast.optional_list(*keys).iter().flatten();
        !keys.chain(ast.list(*values)).all(|node| is_text(*node))
    });
    let has_unsafe_list = [("where", 1), ("tables", 3)]
        .iter()
        .any(|(name, position)| {
            call.argument(name, *position).is_some_and(|argument| {
                let NodeKind::Expr(Expr::List { elts, .. }) = ast.kind(argument) else {
                    return true;
                };
                !ast.list(*elts).iter().all(|node| is_text(*node))
            })
        });
    has_unsafe_select || has_unsafe_list
}

fn django_raw_sql(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        if !calls(file, site, "django.db.models.expressions.RawSQL")
            || !seen_module::is_seen(file, site, "django")
        {
            continue;
        }
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        let is_literal = call
            .argument("sql", 0)
            .is_some_and(|sql| constant_values::text(site.ast, sql).is_some());
        if !is_literal {
            let message = "`RawSQL` can lead to SQL injection".to_owned();
            found.push_range(&file.place, site.range(call.func), message);
        }
    }
}

fn logging_listen(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        if !calls(file, site, "logging.config.listen")
            || !seen_module::is_seen(file, site, "logging")
        {
            continue;
        }
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        if call.keyword("verify").is_none() {
            let message = "insecure `logging.config.listen`".to_owned();
            found.push_range(&file.place, site.range(call.func), message);
        }
    }
}
