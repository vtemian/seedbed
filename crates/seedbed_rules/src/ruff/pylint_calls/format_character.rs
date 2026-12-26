use seedbed_python::{Expr, NodeId, NodeKind, Operator};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::{brace_format, call_arguments, constant_values, percent_format};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const BAD_STRING_FORMAT_CHARACTER: Rule = Rule {
    name: "bad-string-format-character",
    summary: "a format string with an unsupported format character",
    advice: "use a format character that the value supports",
    origin: Origin::Ruff("PLE1300"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        for character in brace_characters(site.ast, site.node).unwrap_or_default() {
            report(file, site, character, found);
        }
    }
    for site in sites::of_kind(file, NodeType::BinOp) {
        if let Some(character) = percent_character(site.ast, site.node) {
            report(file, site, character, found);
        }
    }
}

fn report(file: &FileContext<'_>, site: Site<'_>, character: char, found: &mut Diagnostics) {
    let message = format!("unsupported format character '{character}'");
    found.push_range(&file.place, site.range(site.node), message);
}

fn brace_characters(ast: &Ast, node: NodeId) -> Option<Vec<char>> {
    let call = call_arguments::call(ast, node)?;
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(call.func) else {
        return None;
    };
    if ast.identifier(*attr) != "format" {
        return None;
    }
    let text = constant_values::text(ast, *value)?;
    let parts = brace_format::parse(&text).ok()?;
    let found = parts
        .iter()
        .filter_map(|part| match part {
            brace_format::Part::Field(field) => Some(field),
            brace_format::Part::Literal(_) => None,
        })
        .flat_map(|field| brace_format::unknown_types(field.spec))
        .collect();
    Some(found)
}

fn percent_character(ast: &Ast, node: NodeId) -> Option<char> {
    let NodeKind::Expr(Expr::BinOp {
        left,
        op: Operator::Mod,
        ..
    }) = ast.kind(node)
    else {
        return None;
    };
    let text = constant_values::text(ast, *left)?;
    match percent_format::parse(&text) {
        Err(percent_format::Error::UnsupportedCharacter(character)) => Some(character),
        Ok(_) | Err(_) => None,
    }
}
