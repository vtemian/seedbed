use std::collections::HashSet;

use seedbed_python::{Expr, NodeKind};
use seedbed_python_ast::NodeType;

use super::shared;
use crate::diagnostic::Diagnostics;
use crate::ruff::trees;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const STRIP_WITH_MULTI_CHARACTERS: Rule = Rule {
    name: "strip-with-multi-characters",
    summary: "strip() with a repeated character in its argument",
    advice: "use removeprefix or removesuffix, or list each character once",
    origin: Origin::Ruff("B005"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for call in tree.ast.of_kind(NodeType::Call) {
            let Some((func, [argument], _)) = shared::call_parts(tree.ast, call) else {
                continue;
            };
            let NodeKind::Expr(Expr::Attribute { attr, .. }) = tree.ast.kind(func) else {
                continue;
            };
            let method = tree.ast.identifier(*attr);
            if !matches!(&*method, "strip" | "lstrip" | "rstrip") {
                continue;
            }
            if shared::text(tree.ast, *argument).is_some_and(|value| repeats(&value)) {
                let message = "using `.strip()` with multi-character strings is misleading";
                found.push_range(&file.place, tree.range(call), message.to_owned());
            }
        }
    }
}

fn repeats(value: &str) -> bool {
    let mut seen = HashSet::new();
    !value.chars().all(|character| seen.insert(character))
}
