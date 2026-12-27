use seedbed_python::{TextRange, TokenKind};
use seedbed_python_ast::Ast;

use crate::diagnostic::Diagnostics;
use crate::message::Message;
use crate::ruff::char_width;
use crate::ruff::physical_lines::{self, PhysicalLine};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const LIMIT: usize = 120;
const TAB: usize = 4;
const PRAGMAS: [&str; 8] = [
    "isort", "type", "pyright", "pyrefly", "pylint", "flake8", "ruff", "ty",
];

pub(super) const LINE_TOO_LONG: Rule = Rule {
    name: "line-too-long",
    summary: "a line wider than 120 columns",
    advice: "wrap it",
    origin: Origin::Ruff("E501"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut comments = comments(file.ast).peekable();
    for line in physical_lines::of(file.ast.source()) {
        while comments
            .next_if(|comment| comment.start < line.start)
            .is_some()
        {}
        if line.text.len() * TAB <= LIMIT || width(line.text) <= LIMIT {
            continue;
        }
        let comment = comments.peek().filter(|comment| comment.start < line.end());
        let measured = comment.map_or(line.text, |comment| without_pragma(line, *comment));
        if let Some(start) = overlong(measured) {
            let range = TextRange {
                start: line.start + start,
                end: line.start + measured.len(),
            };
            let width = width(measured);
            let message = Message::default()
                .text("line too long (")
                .above_maximum(width)
                .text(&format!(" > {LIMIT})"));
            found.push_range(&file.place, range, message);
        }
    }
}

fn comments(ast: &Ast) -> impl Iterator<Item = TextRange> + '_ {
    let comments = ast.tokens().iter();
    comments
        .filter(|token| token.kind == TokenKind::Comment)
        .map(|token| token.range)
}

fn without_pragma(line: PhysicalLine<'_>, comment: TextRange) -> &str {
    let from = comment.start.saturating_sub(line.start);
    let to = comment.end.saturating_sub(line.start);
    let text = line.text.get(from..to).unwrap_or_default();
    let pragma = text
        .match_indices('#')
        .find(|(at, _)| is_pragma(text.get(*at + 1..).unwrap_or_default()));
    let kept = pragma.and_then(|(at, _)| line.text.get(..from + at));
    kept.map_or(line.text, str::trim_end)
}

fn is_pragma(content: &str) -> bool {
    let content = content.trim_start();
    let start = content.as_bytes().get(..4);
    let noqa = start.is_some_and(|start| start.eq_ignore_ascii_case(b"noqa"));
    let named = content.split_once(':');
    noqa || content.starts_with("nosec") || named.is_some_and(|(name, _)| PRAGMAS.contains(&name))
}

fn width(text: &str) -> usize {
    text.chars().fold((0, 0), advance).0
}

fn advance((width, column): (usize, usize), character: char) -> (usize, usize) {
    if character == '\t' {
        let offset = TAB - column % TAB;
        (width + offset, column + offset)
    } else {
        (width + char_width::of(character), column + 1)
    }
}

fn overlong(line: &str) -> Option<usize> {
    let measured = width(line);
    let mut chunks = line.split_whitespace();
    let (first, second) = (chunks.next()?, chunks.next()?);
    let last = chunks.last().unwrap_or(second);
    let ends_in_url = last.contains("://") && measured.saturating_sub(width(last)) <= LIMIT;
    let licence = first == "#"
        && matches!(
            second,
            "SPDX-License-Identifier:" | "SPDX-FileCopyrightText:"
        );
    if measured <= LIMIT || ends_in_url || licence {
        return None;
    }
    let mut reached = (0, 0);
    let past = line.char_indices().find(|(_, character)| {
        let before = reached.0;
        reached = advance(reached, *character);
        before >= LIMIT
    });
    Some(past.map_or(line.len(), |(at, _)| at))
}
