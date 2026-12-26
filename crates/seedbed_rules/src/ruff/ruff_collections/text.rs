use seedbed_python::{NodeId, NodeKind, Stmt, TextRange, Token, TokenKind};
use seedbed_python_ast::{Constant, Field, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::annotation_context;
use crate::ruff::ruff_collections::confusables;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const AMBIGUOUS_UNICODE_CHARACTER_STRING: Rule = Rule {
    name: "ambiguous-unicode-character-string",
    summary: "a string with a character that looks like an ASCII one",
    advice: "write the ASCII character",
    origin: Origin::Ruff("RUF001"),
    exempt_roles: &[],
    check: Check::File(check_strings),
};

pub(super) const AMBIGUOUS_UNICODE_CHARACTER_DOCSTRING: Rule = Rule {
    name: "ambiguous-unicode-character-docstring",
    summary: "a docstring with a character that looks like an ASCII one",
    advice: "write the ASCII character",
    origin: Origin::Ruff("RUF002"),
    exempt_roles: &[],
    check: Check::File(check_docstrings),
};

pub(super) const AMBIGUOUS_UNICODE_CHARACTER_COMMENT: Rule = Rule {
    name: "ambiguous-unicode-character-comment",
    summary: "a comment with a character that looks like an ASCII one",
    advice: "write the ASCII character",
    origin: Origin::Ruff("RUF003"),
    exempt_roles: &[],
    check: Check::File(check_comments),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Wanted {
    Strings,
    Docstrings,
}

fn check_strings(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_literals(file, Wanted::Strings, found);
}

fn check_docstrings(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_literals(file, Wanted::Docstrings, found);
}

fn check_comments(file: &FileContext<'_>, found: &mut Diagnostics) {
    if file.ast.source().is_ascii() {
        return;
    }
    for comment in file.ast.comments() {
        report(file, comment.range, "comment", found);
    }
}

fn check_literals(file: &FileContext<'_>, wanted: Wanted, found: &mut Diagnostics) {
    if file.ast.source().is_ascii() {
        return;
    }
    let pieces = literal_pieces(file);
    if pieces.is_empty() {
        return;
    }
    let docstrings = docstrings(file);
    let annotations = whole_annotations(file);
    let kind = match wanted {
        Wanted::Strings => "string",
        Wanted::Docstrings => "docstring",
    };
    for piece in pieces {
        let is_docstring = covers(&docstrings, piece.start);
        if is_docstring == (wanted == Wanted::Docstrings) && !covers(&annotations, piece.start) {
            report(file, piece, kind, found);
        }
    }
}

fn literal_pieces(file: &FileContext<'_>) -> Vec<TextRange> {
    let mut fields: Vec<usize> = Vec::new();
    let mut pieces = Vec::new();
    for token in file.ast.tokens() {
        if is_literal_text(file, token, &mut fields) && !file.ast.text(token.range).is_ascii() {
            pieces.push(token.range);
        }
    }
    pieces
}

fn is_literal_text(file: &FileContext<'_>, token: &Token, fields: &mut Vec<usize>) -> bool {
    let kind = token.kind;
    if kind == TokenKind::String {
        let text = file.ast.text(token.range);
        let prefix = text.split(['"', '\'']).next().unwrap_or_default();
        return !prefix.contains(['b', 'B']);
    }
    if kind == TokenKind::FstringStart || kind == TokenKind::TstringStart {
        fields.push(0);
    } else if kind == TokenKind::FstringEnd || kind == TokenKind::TstringEnd {
        fields.pop();
    } else if let Some(open) = fields.last_mut() {
        if kind == TokenKind::Lbrace {
            *open += 1;
        } else if kind == TokenKind::Rbrace {
            *open = open.saturating_sub(1);
        }
        let is_middle = kind == TokenKind::FstringMiddle || kind == TokenKind::TstringMiddle;
        return is_middle && *open == 0;
    }
    false
}

fn docstrings(file: &FileContext<'_>) -> Vec<TextRange> {
    let ast = file.ast;
    let kinds = [
        NodeType::FunctionDef,
        NodeType::AsyncFunctionDef,
        NodeType::ClassDef,
    ];
    let owners = std::iter::once(ast.root()).chain(ast.of_kinds(&kinds));
    let mut ranges: Vec<TextRange> = owners.filter_map(|owner| docstring(file, owner)).collect();
    ranges.sort_unstable_by_key(|range| range.start);
    ranges
}

fn docstring(file: &FileContext<'_>, owner: NodeId) -> Option<TextRange> {
    let ast = file.ast;
    let is_module = owner.0 == ast.root().0;
    let first = ast
        .children(owner)
        .find(|child| is_module || ast.field(*child) == Some(Field::Body))?;
    let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(first) else {
        return None;
    };
    matches!(ast.constant(*value), Some(Constant::Text(_))).then(|| ast.range(*value))
}

fn whole_annotations(file: &FileContext<'_>) -> Vec<TextRange> {
    let ast = file.ast;
    let mut ranges: Vec<TextRange> = ast
        .of_kind(NodeType::Constant)
        .filter(|node| annotation_context::is_unread_string_annotation(file, *node))
        .map(|node| ast.range(node))
        .collect();
    ranges.sort_unstable_by_key(|range| range.start);
    ranges
}

fn covers(ranges: &[TextRange], at: usize) -> bool {
    let after = ranges.partition_point(|range| range.start <= at);
    after
        .checked_sub(1)
        .and_then(|before| ranges.get(before))
        .is_some_and(|range| at < range.end)
}

fn report(file: &FileContext<'_>, range: TextRange, kind: &str, found: &mut Diagnostics) {
    let text = file.ast.text(range);
    if text.is_ascii() {
        return;
    }
    let mut word = Word::default();
    for (offset, next) in text.char_indices() {
        let start = range.start + offset;
        let found_here = confusables::representant(next).map(|other| (start, next, other));
        if !next.is_alphanumeric() {
            word.close(file, kind, found);
            if let Some(candidate) = found_here.filter(|_| !next.is_ascii()) {
                push(file, kind, candidate, found);
            }
        } else if next.is_ascii() {
            word.has_ascii = true;
        } else if let Some(candidate) = found_here {
            word.candidates.push(candidate);
        } else {
            word.has_other = true;
        }
    }
    word.close(file, kind, found);
}

type Candidate = (usize, char, char);

#[derive(Default)]
struct Word {
    candidates: Vec<Candidate>,
    has_ascii: bool,
    has_other: bool,
}

impl Word {
    fn close(&mut self, file: &FileContext<'_>, kind: &str, found: &mut Diagnostics) {
        if self.has_ascii || !self.has_other {
            for candidate in &self.candidates {
                push(file, kind, *candidate, found);
            }
        }
        self.candidates.clear();
        self.has_ascii = false;
        self.has_other = false;
    }
}

fn push(
    file: &FileContext<'_>,
    kind: &str,
    (start, confusable, other): Candidate,
    found: &mut Diagnostics,
) {
    let range = TextRange {
        start,
        end: start + confusable.len_utf8(),
    };
    let code = u32::from(confusable);
    let message =
        format!("{kind} contains ambiguous `{confusable}` (U+{code:04X}), did you mean `{other}`?");
    found.push_range(&file.place, range, message);
}
