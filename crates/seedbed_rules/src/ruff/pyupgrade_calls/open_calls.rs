use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::{call_arguments, constant_values, resolved_names, seen_name};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const REDUNDANT_OPEN_MODES: Rule = Rule {
    name: "redundant-open-modes",
    summary: "an open mode with letters that change nothing",
    advice: "drop r, t and U where they are implied",
    origin: Origin::Ruff("UP015"),
    exempt_roles: &[],
    check: Check::File(check_modes),
};

pub(super) const OPEN_ALIAS: Rule = Rule {
    name: "open-alias",
    summary: "io.open, an alias of open",
    advice: "call the builtin open",
    origin: Origin::Ruff("UP020"),
    exempt_roles: &[],
    check: Check::File(check_alias),
};

fn check_modes(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        check_mode(file, site, found);
    }
}

fn check_mode(file: &FileContext<'_>, site: Site<'_>, found: &mut Diagnostics) {
    let Some(call) = call_arguments::call(site.ast, site.node) else {
        return;
    };
    let Some(mode) = call.argument("mode", 1) else {
        return;
    };
    let is_redundant =
        constant_values::text(site.ast, mode).is_some_and(|text| is_redundant(&text));
    if !is_redundant {
        return;
    }
    if seen_name::calls(file, site, "aiofiles.open")
        || seen_name::callee(file, site)
            .is_some_and(|name| resolved_names::builtin_member(&name) == Some("open"))
    {
        let message = "unnecessary open mode flags".to_owned();
        found.push_range(&file.place, site.range(mode), message);
    }
}

fn is_redundant(mode: &str) -> bool {
    let mut seen = Vec::new();
    for flag in mode.chars() {
        if !"rwaxbt+U".contains(flag) || seen.contains(&flag) {
            return false;
        }
        seen.push(flag);
    }
    let has = |flag| seen.contains(&flag);
    let writes = ['w', 'a', 'x']
        .into_iter()
        .filter(|flag| has(*flag))
        .count();
    let kinds = writes + usize::from(has('r') || has('U'));
    let is_valid = kinds == 1 && !(has('t') && has('b')) && !(has('U') && writes > 0);
    let is_reading_implied = has('r') && !has('b') && !has('+');
    is_valid && (has('t') || has('U') || is_reading_implied)
}

fn check_alias(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        if seen_name::calls(file, site, "io.open") {
            let message = "use builtin `open`".to_owned();
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}
