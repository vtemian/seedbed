use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::resolved_names;
use crate::ruff::{seen_name, sites, target_version};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const STARMAP_ZIP: Rule = Rule {
    name: "starmap-zip",
    summary: "itertools.starmap over zip",
    advice: "use map",
    origin: Origin::Ruff("RUF058"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let takes_strict = target_version::targets(file, 14);
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        let [_, iterable] = call.args else {
            continue;
        };
        if !call.keywords.is_empty() {
            continue;
        }
        let Some(zip) = call_arguments::call(site.ast, *iterable) else {
            continue;
        };
        if is_mappable(zip, takes_strict)
            && seen_name::calls(file, site, "itertools.starmap")
            && resolved_names::is_builtin_named(file, site.place(zip.func), "zip")
        {
            let message = "`itertools.starmap` called on `zip` iterable".to_owned();
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn is_mappable(zip: Call<'_>, takes_strict: bool) -> bool {
    let keywords_fit = match zip.keywords.len() {
        0 => true,
        1 => takes_strict && zip.keyword("strict").is_some(),
        _ => false,
    };
    let only_starred = !zip.args.is_empty() && zip.all_starred();
    keywords_fit && !only_starred
}
