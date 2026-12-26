use std::collections::BTreeMap;

use seedbed_python::{TextRange, Token, TokenKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::{annotation_context, trees};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const INVALID_ESCAPE_SEQUENCE: Rule = Rule {
    name: "invalid-escape-sequence",
    summary: "a backslash that starts no escape sequence",
    advice: "double it or use a raw string",
    origin: Origin::Ruff("W605"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !file.ast.source().contains('\\') {
        return;
    }
    let skipped = unread_annotations(file);
    let mut invalid: BTreeMap<usize, char> = BTreeMap::new();
    for tree in trees::with_quoted(file) {
        for token in read_pieces(tree.ast) {
            if tree.quoted.is_none() && is_within(&skipped, token.range.start) {
                continue;
            }
            for (at, next) in invalid_escapes(tree.ast, token) {
                let written = TextRange {
                    start: at,
                    end: at + 1,
                };
                let written = tree.verbatim_range(written);
                invalid.extend(written.map(|range| (range.start, next)));
            }
        }
    }
    for (at, next) in invalid {
        let range = TextRange {
            start: at,
            end: at + 1 + next.len_utf8(),
        };
        let message = format!("invalid escape sequence: `\\{next}`");
        found.push_range(&file.place, range, message);
    }
}

fn read_pieces(ast: &Ast) -> Vec<Token> {
    let mut found = Vec::new();
    let mut open: Vec<Interpolated> = Vec::new();
    for token in ast.tokens() {
        if token.kind == TokenKind::String {
            if !is_raw(ast.text(token.range)) {
                found.push(*token);
            }
        } else if token.kind == TokenKind::FstringStart || token.kind == TokenKind::TstringStart {
            open.push(Interpolated {
                raw: is_raw(ast.text(token.range)),
                braces: 0,
            });
        } else if token.kind == TokenKind::FstringMiddle || token.kind == TokenKind::TstringMiddle {
            if open.last().is_some_and(Interpolated::is_read) {
                found.push(*token);
            }
        } else if token.kind == TokenKind::FstringEnd || token.kind == TokenKind::TstringEnd {
            open.pop();
        } else if token.kind == TokenKind::Lbrace {
            if let Some(string) = open.last_mut() {
                string.braces += 1;
            }
        } else if token.kind == TokenKind::Rbrace
            && let Some(string) = open.last_mut()
        {
            string.braces = string.braces.saturating_sub(1);
        }
    }
    found
}

struct Interpolated {
    raw: bool,
    braces: usize,
}

impl Interpolated {
    fn is_read(&self) -> bool {
        !self.raw && self.braces <= 1
    }
}

fn unread_annotations(file: &FileContext<'_>) -> Vec<TextRange> {
    if !file.semantic.defers_annotations() {
        return Vec::new();
    }
    let mut found: Vec<TextRange> = file
        .ast
        .of_kind(NodeType::Constant)
        .filter(|node| annotation_context::is_unread_string_annotation(file, *node))
        .map(|node| file.ast.range(node))
        .collect();
    found.sort_unstable_by_key(|range| range.start);
    found
}

fn is_within(ranges: &[TextRange], at: usize) -> bool {
    let after = ranges.partition_point(|range| range.start <= at);
    after
        .checked_sub(1)
        .and_then(|before| ranges.get(before))
        .is_some_and(|range| at < range.end)
}

fn is_raw(text: &str) -> bool {
    let mut prefix = text.chars().take_while(char::is_ascii_alphabetic);
    prefix.any(|letter| letter.eq_ignore_ascii_case(&'r'))
}

fn invalid_escapes(ast: &Ast, token: Token) -> Vec<(usize, char)> {
    let mut found = Vec::new();
    let mut escaped = None;
    for (offset, _) in ast.text(token.range).match_indices('\\') {
        let at = token.range.start + offset;
        if escaped == Some(at) {
            continue;
        }
        escaped = Some(at + 1);
        let next = ast
            .source()
            .get(at + 1..)
            .and_then(|rest| rest.chars().next());
        found.extend(next.filter(|next| !is_escape(*next)).map(|next| (at, next)));
    }
    found
}

fn is_escape(next: char) -> bool {
    matches!(
        next,
        '\n' | '\r' | '\\' | '\'' | '"' | 'a' | 'b' | 'f' | 'n' | 'r' | 't' | 'v'
    ) || matches!(next, '0'..='7' | 'x' | 'N' | 'u' | 'U')
}
