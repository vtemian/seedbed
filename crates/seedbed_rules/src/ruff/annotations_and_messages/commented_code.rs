use seedbed_python::{TextRange, TokenKind, parse_checked, tokenize};

use crate::diagnostic::Diagnostics;
use crate::ruff::annotations_and_messages::code_text;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const COMMENTED_OUT_CODE: Rule = Rule {
    name: "commented-out-code",
    summary: "a comment that holds Python code",
    advice: "delete the code",
    origin: Origin::Ruff("ERA001"),
    exempt_roles: &[],
    check: Check::File(check_commented_code),
};

fn check_commented_code(file: &FileContext<'_>, found: &mut Diagnostics) {
    let source = file.ast.source();
    let mut skipped_to = 0;
    let comments = file.ast.tokens().iter();
    for token in comments.filter(|token| token.kind == TokenKind::Comment) {
        let range = token.range;
        if range.start < skipped_to {
            continue;
        }
        let (before, line) = line_of(source, range);
        if line == "# /// script"
            && before.is_empty()
            && let Some(end) = script_block_end(source, range.end)
        {
            skipped_to = end;
            continue;
        }
        if before.chars().all(char::is_whitespace) && is_code(line) {
            found.push_range(&file.place, range, "commented-out code".to_owned());
        }
    }
}

fn line_of(source: &str, range: TextRange) -> (&str, &str) {
    let above = source.get(..range.start).unwrap_or_default();
    let start = above.rfind(['\n', '\r']).map_or(0, |at| at + 1);
    let before = above.get(start..).unwrap_or_default();
    let before = before.strip_prefix('\u{feff}').unwrap_or(before);
    let line = source.get(range.start - before.len()..range.end);
    (before, line.unwrap_or_default())
}

fn script_block_end(source: &str, comment_end: usize) -> Option<usize> {
    let mut rest = source.get(comment_end..).unwrap_or_default();
    let mut at = comment_end + after_line_end(rest);
    rest = source.get(at..).unwrap_or_default();
    let mut closed = None;
    while !rest.is_empty() {
        let length = rest.find(['\n', '\r']).unwrap_or(rest.len());
        let line = rest.get(..length).unwrap_or_default();
        let content = match line.strip_prefix('#') {
            Some("") => Some(""),
            Some(comment) => comment.strip_prefix(' '),
            None => None,
        };
        let Some(content) = content else {
            break;
        };
        let next = length + after_line_end(rest.get(length..).unwrap_or_default());
        at += next;
        rest = rest.get(next..).unwrap_or_default();
        if content == "///" {
            closed = Some(at);
        }
    }
    closed
}

fn after_line_end(rest: &str) -> usize {
    if rest.starts_with("\r\n") {
        2
    } else {
        usize::from(rest.starts_with(['\n', '\r']))
    }
}

fn is_code(line: &str) -> bool {
    let code = line.trim_start_matches(['#', ' ', '\t', '\x0c']).trim_end();
    if !code_text::has_an_indicator(code)
        || code_text::has_adjacent_names(code)
        || code_text::is_allowed_comment(code)
    {
        return false;
    }
    code.ends_with('\\') || code_text::is_a_known_opening(code) || parses(code)
}

fn parses(code: &str) -> bool {
    let source = code.as_bytes();
    tokenize(source).is_ok_and(|tokens| parse_checked(source, &tokens).is_ok())
}
