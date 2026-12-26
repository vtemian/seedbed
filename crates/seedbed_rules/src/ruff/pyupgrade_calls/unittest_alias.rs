use seedbed_python::{Expr, NodeKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const DEPRECATED_UNITTEST_ALIAS: Rule = Rule {
    name: "deprecated-unittest-alias",
    summary: "a deprecated unittest assertion alias",
    advice: "call the current assertion method",
    origin: Origin::Ruff("UP005"),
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
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = site.ast.kind(call.func) else {
        return;
    };
    let alias = site.ast.identifier(*attr);
    let Some(target) = replacement(&alias) else {
        return;
    };
    let NodeKind::Expr(Expr::Name { id, .. }) = site.ast.kind(*value) else {
        return;
    };
    if site.ast.identifier(*id) == "self" {
        let message = format!("`{alias}` is deprecated, use `{target}`");
        found.push_range(&file.place, site.range(call.func), message);
    }
}

fn replacement(alias: &str) -> Option<&'static str> {
    match alias {
        "assertEquals" | "failUnlessEqual" => Some("assertEqual"),
        "assertNotEquals" | "failIfEqual" => Some("assertNotEqual"),
        "assertAlmostEquals" | "failUnlessAlmostEqual" => Some("assertAlmostEqual"),
        "assertNotAlmostEquals" | "failIfAlmostEqual" => Some("assertNotAlmostEqual"),
        "assertRegexpMatches" => Some("assertRegex"),
        "assertNotRegexpMatches" => Some("assertNotRegex"),
        "assertRaisesRegexp" => Some("assertRaisesRegex"),
        "failUnlessRaises" => Some("assertRaises"),
        "assert_" | "failUnless" => Some("assertTrue"),
        "failIf" => Some("assertFalse"),
        _ => None,
    }
}
