use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{QualifiedName, Root};

use crate::diagnostic::Diagnostics;
use crate::ruff::{call_arguments, literals, sites};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const REQUEST_WITHOUT_TIMEOUT: Rule = Rule {
    name: "request-without-timeout",
    summary: "an HTTP call that can wait forever",
    advice: "pass a timeout",
    origin: Origin::Ruff("S113"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(library) = site.callee(file).and_then(|name| library_of(&name)) else {
            continue;
        };
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        match call.keyword("timeout") {
            Some((keyword, value)) if literals::is_none(site.ast, value) => {
                let message =
                    format!("probable use of `{library}` call with timeout set to `None`");
                found.push_range(&file.place, site.range(keyword), message);
            }
            None if library == "requests" => {
                let message = format!("probable use of `{library}` call without timeout");
                found.push_range(&file.place, site.range(call.func), message);
            }
            Some(_) | None => {}
        }
    }
}

fn library_of(name: &QualifiedName) -> Option<&'static str> {
    if name.root != Root::Absolute {
        return None;
    }
    let (library, function) = name.path.split_once('.')?;
    let is_method = matches!(
        function,
        "get" | "options" | "head" | "post" | "put" | "patch" | "delete" | "request"
    );
    match library {
        "requests" if is_method => Some("requests"),
        "httpx" if is_method || matches!(function, "stream" | "Client" | "AsyncClient") => {
            Some("httpx")
        }
        _ => None,
    }
}
