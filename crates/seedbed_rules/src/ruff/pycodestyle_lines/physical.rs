use seedbed_python::TextRange;

use crate::diagnostic::Diagnostics;
use crate::ruff::multiline_strings;
use crate::ruff::physical_lines::{self, PhysicalLine};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MIXED_SPACES_AND_TABS: Rule = Rule {
    name: "mixed-spaces-and-tabs",
    summary: "indentation that mixes spaces and tabs",
    advice: "indent with spaces only",
    origin: Origin::Ruff("E101"),
    exempt_roles: &[],
    check: Check::File(mixed),
};

pub(super) const TAB_INDENTATION: Rule = Rule {
    name: "tab-indentation",
    summary: "a tab in the indentation",
    advice: "indent with spaces",
    origin: Origin::Ruff("W191"),
    exempt_roles: &[],
    check: Check::File(tabs),
};

pub(super) const TRAILING_WHITESPACE: Rule = Rule {
    name: "trailing-whitespace",
    summary: "whitespace at the end of a line",
    advice: "delete it",
    origin: Origin::Ruff("W291"),
    exempt_roles: &[],
    check: Check::File(trailing),
};

pub(super) const MISSING_NEWLINE_AT_END_OF_FILE: Rule = Rule {
    name: "missing-newline-at-end-of-file",
    summary: "a file that does not end with a newline",
    advice: "add one",
    origin: Origin::Ruff("W292"),
    exempt_roles: &[],
    check: Check::File(missing_newline),
};

pub(super) const BLANK_LINE_WITH_WHITESPACE: Rule = Rule {
    name: "blank-line-with-whitespace",
    summary: "a blank line that holds whitespace",
    advice: "delete the whitespace",
    origin: Origin::Ruff("W293"),
    exempt_roles: &[],
    check: Check::File(blank),
};

fn mixed(file: &FileContext<'_>, found: &mut Diagnostics) {
    for line in physical_lines::of(file.ast.source()) {
        let indent = line.indentation();
        let text = line.text.get(..indent).unwrap_or_default();
        if text.contains(' ') && text.contains('\t') {
            let message = "indentation contains mixed spaces and tabs".to_owned();
            push(file, (line.start, line.start + indent), message, found);
        }
    }
}

fn tabs(file: &FileContext<'_>, found: &mut Diagnostics) {
    let source = file.ast.source();
    if !source.contains('\t') {
        return;
    }
    let strings = multiline_strings::of(file.ast);
    for line in physical_lines::of(source) {
        let indent = line.indentation();
        let end = line.start + indent;
        let tabbed = line.text.get(..indent).unwrap_or_default().contains('\t');
        if tabbed && end < source.len() && !inside(&strings, (line.start, end)) {
            let message = "indentation contains tabs".to_owned();
            push(file, (line.start, end), message, found);
        }
    }
}

fn inside(strings: &[TextRange], (start, end): (usize, usize)) -> bool {
    let after = strings.partition_point(|string| string.start <= start);
    let before = after.checked_sub(1).and_then(|at| strings.get(at));
    before.is_some_and(|string| end <= string.end)
}

fn trailing(file: &FileContext<'_>, found: &mut Diagnostics) {
    let source = file.ast.source();
    for line in physical_lines::of(source) {
        if let Some(start) = whitespace_start(line)
            && !is_blank(source, line, start)
        {
            let message = "trailing whitespace".to_owned();
            push(file, (start, line.end()), message, found);
        }
    }
}

fn blank(file: &FileContext<'_>, found: &mut Diagnostics) {
    let source = file.ast.source();
    for line in physical_lines::of(source) {
        if whitespace_start(line).is_some_and(|start| is_blank(source, line, start)) {
            let message = "blank line contains whitespace".to_owned();
            push(file, (line.start, line.end()), message, found);
        }
    }
}

fn whitespace_start(line: PhysicalLine<'_>) -> Option<usize> {
    let kept = line.text.trim_end().len();
    (kept < line.text.len()).then_some(line.start + kept)
}

fn is_blank(source: &str, line: PhysicalLine<'_>, start: usize) -> bool {
    let after_mark = line.start > 0 && source.get(..line.start) == Some("\u{feff}");
    start == line.start && !after_mark
}

fn missing_newline(file: &FileContext<'_>, found: &mut Diagnostics) {
    let source = file.ast.source();
    if source.is_empty() || source == "\u{feff}" || source.ends_with(['\n', '\r']) {
        return;
    }
    let message = "no newline at end of file".to_owned();
    push(file, (source.len(), source.len()), message, found);
}

fn push(
    file: &FileContext<'_>,
    (start, end): (usize, usize),
    message: String,
    found: &mut Diagnostics,
) {
    found.push_range(&file.place, TextRange { start, end }, message);
}
