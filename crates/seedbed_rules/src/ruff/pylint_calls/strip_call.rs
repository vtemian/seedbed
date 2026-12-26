use std::collections::HashSet;

use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::sites::{self, Site};
use crate::ruff::typed_bindings::{self, Wanted};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const BAD_STR_STRIP_CALL: Rule = Rule {
    name: "bad-str-strip-call",
    summary: "strip() on a string with a repeated character in its argument",
    advice: "use removeprefix or removesuffix, or list each character once",
    origin: Origin::Ruff("PLE1310"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Text {
    Str,
    Bytes,
}

impl Text {
    fn wanted(self) -> Wanted {
        match self {
            Text::Str => Wanted::Str,
            Text::Bytes => Wanted::Bytes,
        }
    }
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some((method, value, argument)) = parts(site) else {
            continue;
        };
        let Some(wanted) = literal_kind(site.ast, argument) else {
            continue;
        };
        if !repeats(site.ast, argument)
            || literal_kind(site.ast, value).or_else(|| named_kind(file, site, value))
                != Some(wanted)
        {
            continue;
        }
        let message = message(method);
        found.push_range(&file.place, site.range(argument), message);
    }
}

fn message(method: &str) -> String {
    let duplicated = format!("string `{method}` call contains duplicate characters");
    match method {
        "lstrip" => format!("{duplicated} (did you mean `removeprefix`?)"),
        "rstrip" => format!("{duplicated} (did you mean `removesuffix`?)"),
        _ => duplicated,
    }
}

fn parts(site: Site<'_>) -> Option<(&'static str, NodeId, NodeId)> {
    let call = call_arguments::call(site.ast, site.node)?;
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = site.ast.kind(call.func) else {
        return None;
    };
    let method = match &*site.ast.identifier(*attr) {
        "strip" => "strip",
        "lstrip" => "lstrip",
        "rstrip" => "rstrip",
        _ => return None,
    };
    let ([argument], []) = (call.args, call.keywords) else {
        return None;
    };
    Some((method, *value, *argument))
}

fn literal_kind(ast: &Ast, node: NodeId) -> Option<Text> {
    let NodeKind::Expr(Expr::Constant { value, .. }) = ast.kind(node) else {
        return None;
    };
    match value.kind {
        LiteralKind::Str => Some(Text::Str),
        LiteralKind::Bytes => Some(Text::Bytes),
        LiteralKind::Int
        | LiteralKind::Float
        | LiteralKind::Complex
        | LiteralKind::True
        | LiteralKind::False
        | LiteralKind::None
        | LiteralKind::Ellipsis => None,
    }
}

fn repeats(ast: &Ast, node: NodeId) -> bool {
    match ast.constant(node) {
        Some(Constant::Text(text)) => {
            let mut seen = HashSet::new();
            !text.chars().all(|character| seen.insert(character))
        }
        Some(Constant::Bytes(bytes)) => {
            let mut seen = HashSet::new();
            !bytes.iter().all(|byte| seen.insert(*byte))
        }
        Some(_) | None => false,
    }
}

fn named_kind(file: &FileContext<'_>, site: Site<'_>, name: NodeId) -> Option<Text> {
    if !matches!(site.ast.kind(name), NodeKind::Expr(Expr::Name { .. })) {
        return None;
    }
    [Text::Str, Text::Bytes]
        .into_iter()
        .find(|kind| typed_bindings::only_names(file, site.place(name), kind.wanted()))
}
