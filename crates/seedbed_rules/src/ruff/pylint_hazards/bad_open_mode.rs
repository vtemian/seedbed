use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind};
use seedbed_python_ast::{Ast, Constant};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::pylint_hazards::calls;
use crate::ruff::trees::Tree;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;
pub(super) const BAD_OPEN_MODE: Rule = Rule {
    name: "bad-open-mode",
    summary: "a mode that open does not accept",
    advice: "use one of r, w, a or x, with b, t or + as needed",
    origin: Origin::Ruff("PLW1501"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (tree, node) in calls::calls(file) {
        check_call(file, (tree, node), found);
    }
}

fn check_call(file: &FileContext<'_>, (tree, node): (Tree<'_>, NodeId), found: &mut Diagnostics) {
    let Some(call) = call_arguments::call(tree.ast, node) else {
        return;
    };
    let Some(position) = mode_position(file, (tree, node), call) else {
        return;
    };
    let Some(mode) = call.argument("mode", position) else {
        return;
    };
    let Some(text) = string(tree.ast, mode) else {
        return;
    };
    if !is_valid(&text) {
        let message = format!("`{}` is not a valid mode for `open`", text.escape_debug());
        found.push_range(&file.place, tree.range(mode), message);
    }
}

fn mode_position(
    file: &FileContext<'_>,
    (tree, node): (Tree<'_>, NodeId),
    call: Call<'_>,
) -> Option<usize> {
    let NodeKind::Expr(expression) = tree.ast.kind(call.func) else {
        return None;
    };
    if let Expr::Attribute { value, attr, .. } = expression
        && &*tree.ast.identifier(*attr) == "open"
        && call_arguments::call(tree.ast, *value).is_some()
    {
        let path = calls::path(file, tree, *value)?;
        return (path == "pathlib.Path").then_some(0);
    }
    if call.args.len() < 2 && call.keyword("mode").is_none() {
        return None;
    }
    let path = calls::path(file, tree, node)?;
    (path == "builtins.open").then_some(1)
}

fn string(ast: &Ast, node: NodeId) -> Option<String> {
    let NodeKind::Expr(Expr::Constant { value, .. }) = ast.kind(node) else {
        return None;
    };
    if !matches!(value.kind, LiteralKind::Str) {
        return None;
    }
    let Constant::Text(text) = ast.constant(node)? else {
        return None;
    };
    Some(text.into_owned())
}

fn is_valid(mode: &str) -> bool {
    let mut seen = [false; 8];
    for flag in mode.chars() {
        let Some(at) = "rwaxbt+U".find(flag) else {
            return false;
        };
        if seen[at] {
            return false;
        }
        seen[at] = true;
    }
    let [read, write, append, create, binary, text, _, universal] = seen;
    let writes = write || append || create;
    let kinds = [read || universal, write, create, append];
    let chosen = kinds.iter().filter(|kind| **kind).count();
    !(text && binary || universal && writes) && chosen == 1
}
