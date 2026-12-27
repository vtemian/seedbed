use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::time::Duration;

use seedbed_rules::{Diagnostic, Origin, Report, Rule};

use crate::baseline::Baseline;
use crate::project::Analysis;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Format {
    Text,
    Json,
}

pub(crate) fn code(origin: Origin) -> Option<&'static str> {
    match origin {
        Origin::House => None,
        Origin::Ruff(code) | Origin::Pylint(code) => Some(code),
    }
}

fn origin(origin: Origin) -> String {
    match origin {
        Origin::House => "house".to_owned(),
        Origin::Ruff(code) => format!("ruff {code}"),
        Origin::Pylint(code) => format!("pylint {code}"),
    }
}

pub(crate) fn list(rules: &[&'static Rule]) -> String {
    let mut sorted = rules.to_vec();
    sorted.sort_unstable_by_key(|rule| rule.name);
    let name = sorted.iter().map(|rule| rule.name.len()).max().unwrap_or(0);
    let from = sorted
        .iter()
        .map(|rule| origin(rule.origin).len())
        .max()
        .unwrap_or(0);
    let mut listed = String::new();
    for rule in sorted {
        let from_origin = origin(rule.origin);
        let line = format!(
            "{:<name$}  {from_origin:<from$}  {}\n",
            rule.name, rule.summary
        );
        listed.push_str(&line);
    }
    listed
}

pub(crate) fn explanation(rule: &Rule) -> String {
    format!(
        "{}\norigin: {}\nsummary: {}\nadvice: {}\n",
        rule.name,
        origin(rule.origin),
        rule.summary,
        rule.advice
    )
}

pub(crate) fn findings(analysis: &Analysis, found: &[&Diagnostic], format: Format) -> String {
    let report = &analysis.report;
    found
        .iter()
        .map(|diagnostic| match format {
            Format::Text => row(report, diagnostic),
            Format::Json => object(analysis, diagnostic),
        })
        .collect()
}

fn row(report: &Report, found: &Diagnostic) -> String {
    format!(
        "{}:{}:{}: {}: {}\n",
        on_one_line(report.path(found.path)),
        found.position.line,
        found.position.column,
        found.rule,
        on_one_line(&found.message)
    )
}

pub(crate) fn on_one_line(text: &str) -> String {
    let mut shown = String::with_capacity(text.len());
    for character in text.chars() {
        if character.is_control() || reorders_or_breaks(character) {
            shown.extend(character.escape_default());
        } else {
            shown.push(character);
        }
    }
    shown
}

fn reorders_or_breaks(character: char) -> bool {
    matches!(
        character,
        '\u{2028}' | '\u{2029}'
            | '\u{202a}'..='\u{202e}'
            | '\u{2066}'..='\u{2069}'
            | '\u{200e}'
            | '\u{200f}'
            | '\u{61c}'
    )
}

fn object(analysis: &Analysis, found: &Diagnostic) -> String {
    let report = &analysis.report;
    let code = analysis
        .rules
        .iter()
        .find(|rule| rule.name == found.rule)
        .and_then(|rule| code(rule.origin));
    let mut line = format!(
        "{{\"rule\":{},\"path\":{},\"line\":{},\"column\":{},\"message\":{}",
        quoted(found.rule),
        quoted(report.path(found.path)),
        found.position.line,
        found.position.column,
        quoted(&found.message)
    );
    if let Some(code) = code {
        line.push_str(",\"code\":");
        line.push_str(&quoted(code));
    }
    line.push_str("}\n");
    line
}

pub(crate) fn quoted(text: &str) -> String {
    let mut quoted = String::with_capacity(text.len() + 2);
    quoted.push('"');
    for character in text.chars() {
        match character {
            '"' => quoted.push_str("\\\""),
            '\\' => quoted.push_str("\\\\"),
            '\n' => quoted.push_str("\\n"),
            '\r' => quoted.push_str("\\r"),
            '\t' => quoted.push_str("\\t"),
            control if control < ' ' => {
                let code = u32::from(control);
                quoted.push_str("\\u00");
                quoted.extend([code / 16, code % 16].map(hex));
            }
            other => quoted.push(other),
        }
    }
    quoted.push('"');
    quoted
}

fn hex(digit: u32) -> char {
    char::from_digit(digit, 16).unwrap_or('0')
}

pub(crate) fn timings(analysis: &Analysis, total: Duration) -> String {
    let timings = &analysis.report.timings;
    let summed = format!("summed over {} workers", timings.workers);
    let stages = [
        ("discover", analysis.discover, "wall"),
        ("read", timings.read, summed.as_str()),
        ("parse", timings.parse, &summed),
        ("analyse", timings.analyse, &summed),
        ("index", timings.index, &summed),
        ("rules", timings.rules, &summed),
        ("total", total, "wall"),
    ];
    let mut text = String::new();
    for (stage, spent, label) in stages {
        let _infallible: std::fmt::Result =
            writeln!(text, "timings: {stage} {} us {label}", spent.as_micros());
    }
    text
}

pub(crate) fn advice(
    counts: &BTreeMap<&str, usize>,
    rules: &[&Rule],
    baseline: &Baseline,
) -> String {
    let mut text = String::new();
    for rule in rules {
        if let Some(count) = counts.get(rule.name) {
            let held = baseline.sum(rule.name);
            let line = format!(
                "{}: {count} new ({held} in the baseline): {}",
                rule.name, rule.advice
            );
            let _infallible: std::fmt::Result = writeln!(text, "{line}");
        }
    }
    text
}

pub(crate) fn counts(
    report: &Report,
    by_rule: BTreeMap<&str, Vec<&Diagnostic>>,
    rows: bool,
) -> String {
    let width = by_rule.keys().map(|name| name.len()).max().unwrap_or(0);
    let mut sorted: Vec<_> = by_rule.into_iter().collect();
    sorted.sort_by_key(|(name, found)| (found.len(), *name));
    let mut text = String::new();
    for (name, found) in sorted {
        let files: BTreeSet<&str> = found.iter().map(|one| report.path(one.path)).collect();
        let line = format!(
            "{name:<width$}  {} findings in {} files\n",
            found.len(),
            files.len()
        );
        text.push_str(&line);
        if rows {
            text.extend(found.iter().map(|one| format!("    {}", row(report, one))));
        }
    }
    text
}
