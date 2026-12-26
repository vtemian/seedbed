use seedbed_python::{Expr, NodeKind};

use crate::ruff::bandit_config::calls::{Code, Matches, Target};
use crate::ruff::{call_arguments, constant_values, seen_module};

pub(super) fn engine(target: Target<'_, '_>, path: &str, matches: &mut Matches) {
    let range = target.site.range(target.call.func);
    if path == "mako.template.Template" {
        let message =
            "mako templates do not escape by default and are open to cross-site scripting";
        matches.add(Code::Mako, range, message);
        return;
    }
    if path != "jinja2.Environment" {
        return;
    }
    let ast = target.site.ast;
    let Some((keyword, value)) = target.call.keyword("autoescape") else {
        let message = "jinja2 sets `autoescape` to `False` by default; use `autoescape=True` or \
                       `select_autoescape`";
        matches.add(Code::Autoescape, range, message);
        return;
    };
    if constant_values::is_true(ast, value) {
        return;
    }
    if let Some(call) = call_arguments::call(ast, value) {
        let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(call.func) else {
            return;
        };
        if ast.identifier(*id) == "select_autoescape" {
            return;
        }
    }
    let message = "`autoescape=False` is open to cross-site scripting; use `autoescape=True` or \
                   `select_autoescape`";
    matches.add(Code::Autoescape, target.site.range(keyword), message);
}

pub(super) fn markup(target: Target<'_, '_>, path: &str, matches: &mut Matches) {
    if !matches!(path, "markupsafe.Markup" | "flask.Markup") {
        return;
    }
    let Target { file, site, call } = target;
    let [first] = call.args else {
        return;
    };
    let is_literal = constant_values::text(site.ast, *first).is_some()
        || matches!(
            site.ast.constant(*first),
            Some(seedbed_python_ast::Constant::Bytes(_))
        );
    let is_seen = || {
        seen_module::is_seen(file, site, "markupsafe") || seen_module::is_seen(file, site, "flask")
    };
    if !is_literal && is_seen() {
        let message = format!("unsafe use of `{path}`");
        matches.add(Code::Markup, site.range(site.node), message);
    }
}
