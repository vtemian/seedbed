use seedbed_python::{TextRange, TokenKind};

use crate::diagnostic::Diagnostics;
use crate::ruff::physical_lines;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const BIDIRECTIONAL_UNICODE: Rule = Rule {
    name: "bidirectional-unicode",
    summary: "control characters that change the direction of text",
    advice: "remove the character or write it as an escape",
    origin: Origin::Ruff("PLE2502"),
    exempt_roles: &[],
    check: Check::File(check_bidirectional),
};

pub(super) const BACKSPACE: Rule = Rule {
    name: "invalid-character-backspace",
    summary: "an unescaped backspace character in a string",
    advice: "write it as \\b",
    origin: Origin::Ruff("PLE2510"),
    exempt_roles: &[],
    check: Check::File(check_backspace),
};

pub(super) const SUB: Rule = Rule {
    name: "invalid-character-sub",
    summary: "an unescaped SUB character in a string",
    advice: "write it as \\x1a",
    origin: Origin::Ruff("PLE2512"),
    exempt_roles: &[],
    check: Check::File(check_sub),
};

pub(super) const ESC: Rule = Rule {
    name: "invalid-character-esc",
    summary: "an unescaped ESC character in a string",
    advice: "write it as \\x1b",
    origin: Origin::Ruff("PLE2513"),
    exempt_roles: &[],
    check: Check::File(check_esc),
};

pub(super) const ZERO_WIDTH_SPACE: Rule = Rule {
    name: "invalid-character-zero-width-space",
    summary: "an unescaped zero-width-space character in a string",
    advice: "write it as \\u200B",
    origin: Origin::Ruff("PLE2515"),
    exempt_roles: &[],
    check: Check::File(check_zero_width_space),
};

fn check_backspace(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "invalid unescaped character backspace, use \"\\b\" instead";
    report(file, '\u{8}', message, found);
}

fn check_sub(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "invalid unescaped character SUB, use \"\\x1a\" instead";
    report(file, '\u{1a}', message, found);
}

fn check_esc(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "invalid unescaped character ESC, use \"\\x1b\" instead";
    report(file, '\u{1b}', message, found);
}

fn check_zero_width_space(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "invalid unescaped character zero-width-space, use \"\\u200B\" instead";
    report(file, '\u{200b}', message, found);
}

fn report(file: &FileContext<'_>, wanted: char, message: &str, found: &mut Diagnostics) {
    let source = file.ast.source();
    if !source.contains(wanted) {
        return;
    }
    let tokens = file.ast.tokens().iter().filter(|token| {
        matches!(
            token.kind,
            TokenKind::String | TokenKind::FstringMiddle | TokenKind::TstringMiddle
        )
    });
    for token in tokens {
        for (at, _) in file.ast.text(token.range).match_indices(wanted) {
            let start = token.range.start + at;
            let range = TextRange {
                start,
                end: start + wanted.len_utf8(),
            };
            found.push_range(&file.place, range, message.to_owned());
        }
    }
}

const DIRECTIONAL: [char; 11] = [
    '\u{202a}', '\u{202b}', '\u{202c}', '\u{202d}', '\u{202e}', '\u{2066}', '\u{2067}', '\u{2068}',
    '\u{2069}', '\u{200f}', '\u{61c}',
];

fn check_bidirectional(file: &FileContext<'_>, found: &mut Diagnostics) {
    let source = file.ast.source();
    if !source.bytes().any(|byte| matches!(byte, 0xd8 | 0xe2)) {
        return;
    }
    for line in physical_lines::of(source) {
        if !line.text.contains(DIRECTIONAL) {
            continue;
        }
        let range = TextRange {
            start: line.start,
            end: line.end(),
        };
        let message = "contains control characters that can permit obfuscated code";
        found.push_range(&file.place, range, message.to_owned());
    }
}
