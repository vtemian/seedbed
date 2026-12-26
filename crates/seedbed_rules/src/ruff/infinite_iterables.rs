use seedbed_python::{Expr, NodeId, NodeKind};

use crate::ruff::call_arguments;
use crate::ruff::literals;
use crate::ruff::seen_name;
use crate::ruff::sites::Site;
use crate::run::FileContext;

pub(super) fn is_infinite(file: &FileContext<'_>, site: Site<'_>, argument: NodeId) -> bool {
    let ast = site.ast;
    let Some(call) = call_arguments::call(ast, argument) else {
        return false;
    };
    if !matches!(
        ast.kind(call.func),
        NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
    ) {
        return false;
    }
    let Some(name) = seen_name::qualified_name(file, site.place(call.func)) else {
        return false;
    };
    if name.is("itertools.cycle") || name.is("itertools.count") {
        return true;
    }
    if !name.is("itertools.repeat") {
        return false;
    }
    let only_one = call.keywords.is_empty() && call.args.len() == 1;
    let none_second = call.args.len() == 2 && literals::is_none(ast, call.args[1]);
    let none_times = call
        .keyword("times")
        .is_some_and(|(_, value)| literals::is_none(ast, value));
    only_one || none_second || none_times
}
