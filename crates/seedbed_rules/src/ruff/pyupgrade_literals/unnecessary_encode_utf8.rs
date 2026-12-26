use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::{constant_values, sites, string_parts};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const UTF8: &[&str] = &["utf-8", "utf8", "utf_8", "u8", "utf", "cp65001"];

pub(super) const UNNECESSARY_ENCODE_UTF8: Rule = Rule {
    name: "unnecessary-encode-utf8",
    summary: "encoding a string literal as UTF-8 by name",
    advice: "write a bytes literal or drop the argument",
    origin: Origin::Ruff("UP012"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Encoding {
    Omitted,
    Named,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let ast = site.ast;
        let Some(call) = call_arguments::call(ast, site.node) else {
            continue;
        };
        let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(call.func) else {
            continue;
        };
        if ast.identifier(*attr) == "encode" && is_redundant(ast, *value, call) {
            let message = "unnecessary UTF-8 encode call or argument".to_owned();
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn is_redundant(ast: &Ast, value: NodeId, call: Call<'_>) -> bool {
    if matches!(ast.kind(value), NodeKind::Expr(Expr::JoinedStr { .. })) {
        return encoding(ast, call) == Some(Encoding::Named);
    }
    let NodeKind::Expr(Expr::Constant { value: literal, .. }) = ast.kind(value) else {
        return false;
    };
    if !matches!(literal.kind, LiteralKind::Str) || has_text_only_escapes(ast, value) {
        return false;
    }
    encoding(ast, call).is_some_and(|encoding| {
        encoding == Encoding::Named
            || constant_values::text(ast, value).is_some_and(|text| text.is_ascii())
    })
}

fn encoding(ast: &Ast, call: Call<'_>) -> Option<Encoding> {
    let named = match (call.args, call.keywords) {
        ([], []) => return Some(Encoding::Omitted),
        ([argument], []) => *argument,
        ([], [keyword]) => {
            let (arg, value) = call_arguments::keyword_parts(ast, *keyword)?;
            if ast.identifier(arg?) != "encoding" {
                return None;
            }
            value
        }
        _ => return None,
    };
    let text = constant_values::text(ast, named)?.to_lowercase();
    UTF8.contains(&text.as_str()).then_some(Encoding::Named)
}

fn has_text_only_escapes(ast: &Ast, node: NodeId) -> bool {
    string_parts::of(ast, node).any(|part| {
        string_parts::split(ast.text(part))
            .is_some_and(|literal| !literal.is_raw() && escapes_beyond_bytes(literal.content))
    })
}

fn escapes_beyond_bytes(content: &str) -> bool {
    let mut characters = content.chars();
    while let Some(character) = characters.next() {
        if character != '\\' {
            continue;
        }
        match characters.next() {
            Some('N' | 'u' | 'U') => return true,
            Some('4'..='7') => {
                let digits = characters.clone().take(2);
                if digits.filter(|digit| ('0'..='7').contains(digit)).count() == 2 {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}
