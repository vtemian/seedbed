use seedbed_python::{Expr, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::{constant_values, seen_module, sites};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const TARFILE_UNSAFE_MEMBERS: Rule = Rule {
    name: "tarfile-unsafe-members",
    summary: "tarfile extractall without a safe filter",
    advice: "pass filter=\"data\"",
    origin: Origin::Ruff("S202"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let ast = site.ast;
        let Some(call) = call_arguments::call(ast, site.node) else {
            continue;
        };
        let NodeKind::Expr(Expr::Attribute { attr, .. }) = ast.kind(call.func) else {
            continue;
        };
        if ast.identifier(*attr) != "extractall" || has_safe_filter(ast, call) {
            continue;
        }
        if seen_module::is_seen(file, site, "tarfile") {
            let message = "uses of `tarfile.extractall()`".to_owned();
            found.push_range(&file.place, site.range(call.func), message);
        }
    }
}

fn has_safe_filter(ast: &Ast, call: Call<'_>) -> bool {
    call.keyword("filter")
        .and_then(|(_, value)| constant_values::text(ast, value))
        .is_some_and(|filter| filter == "data" || filter == "tar")
}
