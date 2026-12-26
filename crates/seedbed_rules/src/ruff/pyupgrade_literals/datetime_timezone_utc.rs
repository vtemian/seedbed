use seedbed_python::{Expr, NodeKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::{seen_name, sites, target_version};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const DATETIME_TIMEZONE_UTC: Rule = Rule {
    name: "datetime-timezone-utc",
    summary: "datetime.timezone.utc where datetime.UTC exists",
    advice: "use datetime.UTC",
    origin: Origin::Ruff("UP017"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 11) {
        return;
    }
    for site in sites::of_kind(file, NodeType::Attribute) {
        let NodeKind::Expr(Expr::Attribute { attr, .. }) = site.ast.kind(site.node) else {
            continue;
        };
        if site.ast.identifier(*attr) == "utc"
            && seen_name::qualified_name(file, site.place(site.node))
                .is_some_and(|name| name.is("datetime.timezone.utc"))
        {
            let message = "use the datetime.UTC alias".to_owned();
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}
