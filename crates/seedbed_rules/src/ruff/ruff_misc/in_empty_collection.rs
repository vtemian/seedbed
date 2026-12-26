use seedbed_python::{CmpOperator, Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::ruff_misc::builtin_names::builtin_among;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const EMPTY_WHEN_BARE: &[&str] = &[
    "builtins.list",
    "builtins.tuple",
    "builtins.set",
    "builtins.frozenset",
    "builtins.dict",
    "builtins.bytes",
    "builtins.bytearray",
    "builtins.str",
];

const EMPTY_WHEN_GIVEN_EMPTY: &[&str] = &["builtins.set", "builtins.frozenset"];

pub(super) const IN_EMPTY_COLLECTION: Rule = Rule {
    name: "in-empty-collection",
    summary: "a membership test on an empty collection",
    advice: "remove the test",
    origin: Origin::Ruff("RUF060"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Compare) {
        let NodeKind::Expr(Expr::Compare {
            ops, comparators, ..
        }) = site.ast.kind(site.node)
        else {
            continue;
        };
        let ([CmpOperator::In | CmpOperator::NotIn], [right]) =
            (site.ast.operators(*ops), site.ast.list(*comparators))
        else {
            continue;
        };
        if is_empty(file, site, *right) {
            let message = "unnecessary membership test on empty collection".to_owned();
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn is_empty(file: &FileContext<'_>, site: Site<'_>, node: NodeId) -> bool {
    let ast = site.ast;
    let mut node = node;
    loop {
        if let NodeKind::Expr(Expr::List { elts, .. } | Expr::Tuple { elts, .. }) = ast.kind(node) {
            return elts.len == 0;
        }
        if let NodeKind::Expr(Expr::Set { elts }) = ast.kind(node) {
            return elts.len == 0;
        }
        if let NodeKind::Expr(Expr::Dict { keys, .. }) = ast.kind(node) {
            return keys.len == 0;
        }
        if let NodeKind::Expr(Expr::JoinedStr { .. }) = ast.kind(node) {
            return is_empty_f_string(ast, node);
        }
        let Some(call) = call_arguments::call(ast, node) else {
            return is_empty_text(ast, node);
        };
        if call.args.is_empty() && call.keywords.is_empty() {
            return builtin_among(file, site, call.func, EMPTY_WHEN_BARE);
        }
        match call.positional(0) {
            Some(first) if builtin_among(file, site, call.func, EMPTY_WHEN_GIVEN_EMPTY) => {
                node = first;
            }
            _ => return false,
        }
    }
}

fn is_empty_text(ast: &Ast, node: NodeId) -> bool {
    match ast.constant(node) {
        Some(Constant::Text(text)) => text.is_empty(),
        Some(Constant::Bytes(bytes)) => bytes.is_empty(),
        Some(_) | None => false,
    }
}

fn is_empty_f_string(ast: &Ast, node: NodeId) -> bool {
    let mut waiting = vec![node];
    while let Some(node) = waiting.pop() {
        let NodeKind::Expr(Expr::JoinedStr { values }) = ast.kind(node) else {
            if matches!(ast.constant(node), Some(Constant::Text(text)) if text.is_empty()) {
                continue;
            }
            return false;
        };
        for part in ast.list(*values) {
            let NodeKind::Expr(Expr::FormattedValue {
                value,
                conversion,
                format_spec,
            }) = ast.kind(*part)
            else {
                waiting.push(*part);
                continue;
            };
            if *conversion != u32::MAX || format_spec.is_some() {
                return false;
            }
            waiting.push(*value);
        }
    }
    true
}
