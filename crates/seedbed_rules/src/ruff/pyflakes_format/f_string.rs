use seedbed_python::{Expr, NodeKind, TextRange, TokenKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const F_STRING_MISSING_PLACEHOLDERS: Rule = Rule {
    name: "f-string-missing-placeholders",
    summary: "an f-string without any placeholders",
    advice: "remove the f prefix",
    origin: Origin::Ruff("F541"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::JoinedStr) {
        if has_placeholder(site) {
            continue;
        }
        for range in parts(site) {
            let message = "an f-string without any placeholders".to_owned();
            found.push_range(&file.place, range, message);
        }
    }
}

fn has_placeholder(site: Site<'_>) -> bool {
    let NodeKind::Expr(Expr::JoinedStr { values }) = site.ast.kind(site.node) else {
        return false;
    };
    site.ast.list(*values).iter().any(|value| {
        matches!(
            site.ast.kind(*value),
            NodeKind::Expr(Expr::FormattedValue { .. })
        )
    })
}

fn parts(site: Site<'_>) -> Vec<TextRange> {
    let (own, reported) = (site.ast.range(site.node), site.range(site.node));
    let is_shifted = own.end - own.start == reported.end - reported.start;
    let tokens = site.ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < own.start);
    let mut open = Vec::new();
    let mut parts = Vec::new();
    for token in tokens
        .iter()
        .skip(first)
        .take_while(|token| token.range.start < own.end)
    {
        if token.kind == TokenKind::FstringStart {
            open.push(token.range.start);
        } else if token.kind == TokenKind::FstringEnd
            && let Some(start) = open.pop()
        {
            parts.push(if is_shifted {
                TextRange {
                    start: reported.start + (start - own.start),
                    end: reported.start + (token.range.end - own.start),
                }
            } else {
                reported
            });
        }
    }
    parts
}
