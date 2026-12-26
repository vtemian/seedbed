use seedbed_python::{Expr, NodeKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::{assigned_call, call_arguments, constant_values, sites};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const FLASK_DEBUG_TRUE: Rule = Rule {
    name: "flask-debug-true",
    summary: "a Flask app run with debug=True",
    advice: "turn the debugger on through configuration only",
    origin: Origin::Ruff("S201"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let ast = site.ast;
        let Some(call) = call_arguments::call(ast, site.node) else {
            continue;
        };
        let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(call.func) else {
            continue;
        };
        if ast.identifier(*attr) != "run" {
            continue;
        }
        let Some((debug, _)) = call
            .keyword("debug")
            .filter(|(_, value)| constant_values::is_true(ast, *value))
        else {
            continue;
        };
        if assigned_call::name_of(file, site, *value).is_some_and(|name| name.is("flask.Flask")) {
            let message = "use of `debug=True` in Flask app detected";
            found.push_range(&file.place, site.range(debug), message.to_owned());
        }
    }
}
