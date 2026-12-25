use seedbed_python::TextRange;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const OPENERS: [&[u8]; 3] = [b"\"\"\"{", b"\\\"\\\"\\\"{", b"'''{"];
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
    let source = file.ast.source().as_bytes();
    let mut from = 0;
    while let Some(start) = (from..source.len()).find(|at| opens_at(source, *at)) {
        let range = TextRange { start, end: start };
        found.push_range(&file.place, range, MESSAGE.to_owned());
        from = line_end(source, start);
    }
}

fn line_end(source: &[u8], from: usize) -> usize {
    (from..source.len())
        .find(|at| matches!(source.get(*at), Some(b'\n' | b'\r')))
        .unwrap_or(source.len())
}

fn opens_at(source: &[u8], start: usize) -> bool {
    let rest = source.get(start..).unwrap_or_default();
    OPENERS.iter().any(|opener| rest.starts_with(opener))
}
