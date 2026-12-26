use seedbed_python::TextRange;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const OPENERS: [&str; 3] = ["\"\"\"", "\\\"\\\"\\\"", "'''"];
const MESSAGE: &str = "user words interpolated inside raw triple quotes";

pub(crate) const INTERPOLATED_DOCSTRING: Rule = Rule {
    name: "interpolated-docstring",
    summary: "a line that puts a triple quote right before `{`",
    advice: "put user words in a helper that fences them",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let source = file.ast.source();
    let mut from = 0;
    for (brace, _) in source.match_indices('{') {
        let Some(start) = opener_start(source, brace).filter(|start| *start >= from) else {
            continue;
        };
        let range = TextRange { start, end: start };
        found.push_range(&file.place, range, MESSAGE.to_owned());
        from = line_end(source, start);
    }
}

fn opener_start(source: &str, brace: usize) -> Option<usize> {
    let before = source.get(..brace)?;
    let quotes = OPENERS.iter().find(|quotes| before.ends_with(**quotes))?;
    Some(brace - quotes.len())
}

fn line_end(source: &str, from: usize) -> usize {
    let rest = source.get(from..).unwrap_or_default();
    rest.find(['\n', '\r'])
        .map_or(source.len(), |length| from + length)
}
