use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::called_names;
use crate::ruff::trees::{self, Tree};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const KEYWORDS: &[&str] = &[
    "False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue",
    "def", "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import",
    "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while",
    "with", "yield",
];

pub(super) const UNNECESSARY_DICT_KWARGS: Rule = Rule {
    name: "unnecessary-dict-kwargs",
    summary: "keyword arguments passed through a dict literal",
    advice: "pass the keyword arguments directly",
    origin: Origin::Ruff("PIE804"),
    exempt_roles: &[],
    check: Check::File(check_kwargs),
};

pub(super) const UNNECESSARY_RANGE_START: Rule = Rule {
    name: "unnecessary-range-start",
    summary: "range with a start of 0",
    advice: "drop the start argument",
    origin: Origin::Ruff("PIE808"),
    exempt_roles: &[],
    check: Check::File(check_range),
};

fn check_kwargs(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kind(NodeType::Call) {
            let NodeKind::Expr(Expr::Call { keywords, .. }) = tree.ast.kind(node) else {
                continue;
            };
            let keywords = tree.ast.list(*keywords).iter();
            for keyword in keywords.filter(|keyword| is_needless(tree, **keyword)) {
                let message = "unnecessary dict kwargs".to_owned();
                found.push_range(&file.place, tree.range(*keyword), message);
            }
        }
    }
}

fn is_needless(tree: Tree<'_>, keyword: NodeId) -> bool {
    let ast = tree.ast;
    let NodeKind::Keyword(keyword) = ast.kind(keyword) else {
        return false;
    };
    if keyword.arg.is_some() {
        return false;
    }
    let NodeKind::Expr(Expr::Dict { keys, .. }) = ast.kind(keyword.value) else {
        return false;
    };
    let keys = ast.optional_list(*keys);
    if matches!(keys, [None]) {
        return true;
    }
    keys.iter().all(|key| {
        key.is_some_and(
            |key| matches!(ast.constant(key), Some(Constant::Text(text)) if is_identifier(&text)),
        )
    })
}

fn is_identifier(text: &str) -> bool {
    let mut characters = text.chars();
    characters
        .next()
        .is_some_and(|first| first == '_' || first.is_alphabetic())
        && characters.all(|next| next == '_' || next.is_alphanumeric())
        && !KEYWORDS.contains(&text)
}

fn check_range(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kind(NodeType::Call) {
            let Some(start) = zero_start(file, tree, node) else {
                continue;
            };
            let message = "unnecessary start argument in range".to_owned();
            found.push_range(&file.place, tree.range(start), message);
        }
    }
}

fn zero_start(file: &FileContext<'_>, tree: Tree<'_>, call: NodeId) -> Option<NodeId> {
    let ast = tree.ast;
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(call)
    else {
        return None;
    };
    if keywords.len != 0 {
        return None;
    }
    let [start, _] = ast.list(*args) else {
        return None;
    };
    let Some(Constant::Integer(value)) = ast.constant(*start) else {
        return None;
    };
    let is_range = value.small() == Some(0)
        && called_names::builtin_or_path(file, tree.place(*func)).as_deref()
            == Some("builtins.range");
    is_range.then_some(*start)
}
