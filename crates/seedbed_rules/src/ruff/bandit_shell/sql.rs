use seedbed_python::{Expr, NodeId, NodeKind, Operator, TextRange, TokenKind};
use seedbed_python_ast::{Ast, Field, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::bandit_shell::{concatenation, query};
use crate::ruff::sites::{self, Site};
use crate::ruff::{call_arguments, constant_values};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const HARDCODED_SQL_EXPRESSION: Rule = Rule {
    name: "hardcoded-sql-expression",
    summary: "an SQL query built from strings",
    advice: "pass parameters to the database driver",
    origin: Origin::Ruff("S608"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::BinOp) {
        report(file, found, site, binary_text(site));
    }
    for site in sites::of_kind(file, NodeType::Call) {
        report(file, found, site, format_text(site));
    }
    for site in sites::of_kind(file, NodeType::JoinedStr) {
        report(file, found, site, interpolated_text(site));
    }
}

fn report(file: &FileContext<'_>, found: &mut Diagnostics, site: Site<'_>, text: Option<String>) {
    if text.is_some_and(|text| query::is_query(&text)) {
        let message = "possible SQL injection through a query built from strings".to_owned();
        found.push_range(&file.place, site.range(site.node), message);
    }
}

fn binary_text(site: Site<'_>) -> Option<String> {
    let ast = site.ast;
    let NodeKind::Expr(Expr::BinOp { left, op, .. }) = ast.kind(site.node) else {
        return None;
    };
    if matches!(op, Operator::Mod) {
        return escaped_text(ast, *left);
    }
    if !matches!(op, Operator::Add) {
        return None;
    }
    let is_nested = ast
        .parent(site.node)
        .is_some_and(|parent| matches!(ast.kind(parent), NodeKind::Expr(Expr::BinOp { .. })));
    (!is_nested && concatenation::is_of_strings(ast, site.node))
        .then(|| concatenation::unparsed(ast, site.node))
}

fn format_text(site: Site<'_>) -> Option<String> {
    let call = call_arguments::call(site.ast, site.node)?;
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = site.ast.kind(call.func) else {
        return None;
    };
    (site.ast.identifier(*attr) == "format")
        .then(|| escaped_text(site.ast, *value))
        .flatten()
}

fn escaped_text(ast: &Ast, node: NodeId) -> Option<String> {
    constant_values::text(ast, node).map(|text| text.escape_default().to_string())
}

fn interpolated_text(site: Site<'_>) -> Option<String> {
    let ast = site.ast;
    let NodeKind::Expr(Expr::JoinedStr { values }) = ast.kind(site.node) else {
        return None;
    };
    let has_interpolation = ast.list(*values).iter().any(|value| {
        matches!(
            ast.kind(*value),
            NodeKind::Expr(Expr::FormattedValue { .. })
        )
    });
    let is_format_specification = ast.parent(site.node).is_some_and(|parent| {
        matches!(
            ast.kind(parent),
            NodeKind::Expr(Expr::FormattedValue { .. })
        )
    }) && ast.field(site.node) == Some(Field::FormatSpec);
    (has_interpolation && !is_format_specification).then(|| raw_contents(ast, site.node))
}

fn raw_contents(ast: &Ast, node: NodeId) -> String {
    let range = ast.range(node);
    let tokens = ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < range.start);
    let mut contents = String::new();
    let mut depth = 0_usize;
    let mut body_start = 0;
    for token in tokens.iter().skip(first) {
        if token.range.start >= range.end {
            break;
        }
        let is_start = matches!(token.kind, TokenKind::FstringStart);
        if is_start {
            if depth == 0 {
                body_start = token.range.end;
            }
            depth += 1;
        } else if matches!(token.kind, TokenKind::FstringEnd) {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                let body = TextRange {
                    start: body_start,
                    end: token.range.start,
                };
                contents.push_str(ast.text(body));
            }
        } else if depth == 0 && matches!(token.kind, TokenKind::String) {
            contents.push_str(concatenation::between_quotes(ast.text(token.range)));
        }
    }
    contents
}
