use seedbed_python::NodeKind;
use seedbed_python_ast::{Ast, NodeType};

use super::shared;
use crate::diagnostic::Diagnostics;
use crate::ruff::sites;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_COLLECTION_CALL: Rule = Rule {
    name: "unnecessary-collection-call",
    summary: "a call of dict, list or tuple that a literal can replace",
    advice: "write the literal",
    origin: Origin::Ruff("C408"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = shared::call(site.ast, site.node) else {
            continue;
        };
        if !call.args.is_empty() {
            continue;
        }
        let Some(name) = shared::builtin_called(file, site, call.func, &["dict", "list", "tuple"])
        else {
            continue;
        };
        let is_replaceable = call.keywords.is_empty()
            || (name == "dict" && call.keywords.iter().all(|node| is_named(site.ast, *node)));
        if is_replaceable {
            let message = format!("unnecessary `{name}()` call (rewrite as a literal)");
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn is_named(ast: &Ast, keyword: seedbed_python::NodeId) -> bool {
    matches!(ast.kind(keyword), NodeKind::Keyword(keyword) if keyword.arg.is_some())
}
