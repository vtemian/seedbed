use seedbed_python::{Expr, NodeKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::{call_arguments, sites};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_DIRECT_LAMBDA_CALL: Rule = Rule {
    name: "unnecessary-direct-lambda-call",
    summary: "a lambda called where it is written",
    advice: "write the expression inline",
    origin: Origin::Ruff("PLC3002"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        if matches!(
            site.ast.kind(call.func),
            NodeKind::Expr(Expr::Lambda { .. })
        ) {
            let message = "lambda called directly: write the expression inline".to_owned();
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}
