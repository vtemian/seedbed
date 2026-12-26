use std::collections::BTreeSet;

use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, Operator};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::percent_format::{self, Part, Precision, Quantity, Spec};
use crate::ruff::sites::{self, Site};
use crate::ruff::{constant_values, identifiers, string_parts};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const PRINTF_STRING_FORMATTING: Rule = Rule {
    name: "printf-string-formatting",
    summary: "formatting with the % operator",
    advice: "use format or an f-string",
    origin: Origin::Ruff("UP031"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::BinOp) {
        let NodeKind::Expr(Expr::BinOp {
            left,
            op: Operator::Mod,
            right,
        }) = site.ast.kind(site.node)
        else {
            continue;
        };
        if let Some(node) = flagged(site, *left, *right) {
            let message = "use format instead of percent formatting".to_owned();
            found.push_range(&file.place, site.range(node), message);
        }
    }
}

fn flagged(site: Site<'_>, left: NodeId, right: NodeId) -> Option<NodeId> {
    let ast = site.ast;
    if !is_text(ast, left) {
        return None;
    }
    let is_dict = matches!(ast.kind(right), NodeKind::Expr(Expr::Dict { .. }));
    for part in string_parts::of(ast, left) {
        let literal = string_parts::split(ast.text(part))?;
        let parsed = percent_format::parse(literal.content).ok()?;
        let convertible = parsed.iter().all(|part| match part {
            Part::Literal(_) => true,
            Part::Spec(spec) => is_convertible(spec, is_dict),
        });
        if !convertible {
            return Some(left);
        }
    }
    if let NodeKind::Expr(Expr::Dict { keys, .. }) = ast.kind(right) {
        let is_named = names_arguments(ast, right, ast.optional_list(*keys));
        return Some(if is_named { site.node } else { left });
    }
    matches!(
        ast.kind(right),
        NodeKind::Expr(
            Expr::Constant { .. }
                | Expr::JoinedStr { .. }
                | Expr::Name { .. }
                | Expr::Attribute { .. }
                | Expr::Subscript { .. }
                | Expr::Call { .. }
                | Expr::Tuple { .. }
        )
    )
    .then_some(site.node)
}

fn is_text(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Constant { value, .. }) if matches!(value.kind, LiteralKind::Str)
    )
}

fn is_convertible(spec: &Spec<'_>, is_dict: bool) -> bool {
    let from_values = Some(Precision::Of(Quantity::FromValues));
    if spec.width == Some(Quantity::FromValues) || spec.precision == from_values {
        return false;
    }
    if matches!(spec.conversion, 'd' | 'i' | 'u' | 'c') || spec.key == Some("") {
        return false;
    }
    let is_nontrivial = !spec.flags.is_empty() || spec.width.is_some() || spec.precision.is_some();
    if is_nontrivial && matches!(spec.conversion, 'a' | 'r') {
        return false;
    }
    if spec.width.is_some() && spec.conversion == 's' {
        return false;
    }
    !is_dict || spec.key.is_some()
}

fn names_arguments(ast: &Ast, dict: NodeId, keys: &[Option<NodeId>]) -> bool {
    let mut seen = BTreeSet::new();
    let mut is_indented = false;
    for key in keys.iter().flatten() {
        let Some(name) = constant_values::text(ast, *key) else {
            return false;
        };
        if !identifiers::is_identifier(&name) || !seen.insert(name) {
            return false;
        }
        is_indented = is_indented || starts_line(ast.source(), ast.range(*key).start);
    }
    let is_multiline = ast.text(ast.range(dict)).contains(['\n', '\r']);
    !keys.is_empty() && (!is_multiline || is_indented)
}

fn starts_line(source: &str, at: usize) -> bool {
    let before = source.get(..at).unwrap_or_default();
    let before = before.trim_end_matches([' ', '\t', '\x0c']);
    before.is_empty() || before.ends_with(['\n', '\r'])
}
