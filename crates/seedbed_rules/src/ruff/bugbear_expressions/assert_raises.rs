use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use super::shared;
use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ASSERT_RAISES_EXCEPTION: Rule = Rule {
    name: "assert-raises-exception",
    summary: "a test that expects Exception or BaseException",
    advice: "expect the specific exception",
    origin: Origin::Ruff("B017"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::WithItem) {
        let NodeKind::WithItem(item) = site.ast.kind(site.node) else {
            continue;
        };
        if item.optional_vars.is_none() {
            report(file, site, item.context_expr, found);
        }
    }
    for site in sites::of_kind(file, NodeType::Call) {
        let Some((_, args, keywords)) = shared::call_parts(site.ast, site.node) else {
            continue;
        };
        if args.len() >= 2 || keyword(site.ast, keywords, "func").is_some() {
            report(file, site, site.node, found);
        }
    }
}

fn report(file: &FileContext<'_>, site: Site<'_>, call: NodeId, found: &mut Diagnostics) {
    if let Some(expected) = blind_exception(file, site, call) {
        let message = format!("do not assert blind exception: `{expected}`");
        found.push_range(&file.place, site.range(call), message);
    }
}

fn blind_exception(file: &FileContext<'_>, site: Site<'_>, call: NodeId) -> Option<&'static str> {
    let ast = site.ast;
    let (func, args, keywords) = shared::call_parts(ast, call)?;
    let is_method = matches!(
        ast.kind(func),
        NodeKind::Expr(Expr::Attribute { attr, .. })
            if ast.identifier(*attr) == "assertRaises"
    );
    let is_pytest = shared::is_named_at(file, site, func, "pytest.raises");
    if !is_method && !is_pytest {
        return None;
    }
    if is_pytest
        && (keyword(ast, keywords, "match").is_some()
            || args.get(1).is_some_and(|arg| is_string(ast, *arg)))
    {
        return None;
    }
    let name = if is_pytest {
        "expected_exception"
    } else {
        "exception"
    };
    let expected = keyword(ast, keywords, name).or_else(|| args.first().copied())?;
    ["Exception", "BaseException"]
        .into_iter()
        .find(|builtin| shared::is_named_at(file, site, expected, &format!("builtins.{builtin}")))
}

fn keyword(ast: &Ast, keywords: &[NodeId], name: &str) -> Option<NodeId> {
    keywords.iter().find_map(|node| {
        let NodeKind::Keyword(keyword) = ast.kind(*node) else {
            return None;
        };
        let arg = keyword.arg?;
        (ast.identifier(arg) == name).then_some(keyword.value)
    })
}

fn is_string(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Constant { value, .. })
            if matches!(value.kind, LiteralKind::Str | LiteralKind::Bytes)
    )
}
