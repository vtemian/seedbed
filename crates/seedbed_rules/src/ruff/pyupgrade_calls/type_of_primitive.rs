use seedbed_python::{Expr, LiteralKind, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::{call_arguments, resolved_names};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const TYPE_OF_PRIMITIVE: Rule = Rule {
    name: "type-of-primitive",
    summary: "type() of a literal",
    advice: "name the builtin type",
    origin: Origin::Ruff("UP003"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        check_call(file, site, found);
    }
}

fn check_call(file: &FileContext<'_>, site: Site<'_>, found: &mut Diagnostics) {
    let Some(call) = call_arguments::call(site.ast, site.node) else {
        return;
    };
    let [argument] = call.args else {
        return;
    };
    let Some(builtin) = primitive(site.ast, *argument) else {
        return;
    };
    if resolved_names::is_builtin_named(file, site.place(call.func), "type") {
        let message = format!("use `{builtin}` instead of `type(...)`");
        found.push_range(&file.place, site.range(site.node), message);
    }
}

fn primitive(ast: &Ast, node: seedbed_python::NodeId) -> Option<&'static str> {
    let NodeKind::Expr(Expr::Constant { value, .. }) = ast.kind(node) else {
        return None;
    };
    match value.kind {
        LiteralKind::True | LiteralKind::False => Some("bool"),
        LiteralKind::Str => Some("str"),
        LiteralKind::Bytes => Some("bytes"),
        LiteralKind::Int => Some("int"),
        LiteralKind::Float => Some("float"),
        LiteralKind::Complex => Some("complex"),
        LiteralKind::None | LiteralKind::Ellipsis => None,
    }
}
