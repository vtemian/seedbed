use std::iter::once;

use seedbed_python::TextRange;

use crate::diagnostic::Diagnostics;
use crate::message::Message;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const MAX_LINES: usize = 999;

pub(crate) const FILE_SIZE: Rule = Rule {
    name: "file-size",
    summary: "a file of more than 999 lines",
    advice: "split the file by responsibility",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let source = file.ast.source().as_bytes();
    let mut starts = line_starts(source);
    let Some(start) = starts.nth(MAX_LINES) else {
        return;
    };
    let count = MAX_LINES + 1 + starts.count();
    let range = TextRange { start, end: start };
    let message = Message::default()
        .above_maximum(count)
        .text(&format!(" lines, maximum {MAX_LINES}"));
    found.push_range(&file.place, range, message);
}

fn line_starts(source: &[u8]) -> impl Iterator<Item = usize> + '_ {
    let after_breaks = source
        .iter()
        .enumerate()
        .filter(|(at, byte)| ends_line(source, *at, **byte))
        .map(|(at, _)| at + 1);
    once(0)
        .chain(after_breaks)
        .filter(|start| *start < source.len())
}

fn ends_line(source: &[u8], at: usize, byte: u8) -> bool {
    byte == b'\n' || (byte == b'\r' && source.get(at + 1) != Some(&b'\n'))
}
