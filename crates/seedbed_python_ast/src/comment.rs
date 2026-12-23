use seedbed_python::{TextRange, TokenKind};

use crate::{Ast, LineIndex};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Placement {
    OwnLine,
    Trailing,
}

#[derive(Clone, Copy)]
pub struct Comment<'ast> {
    pub text: &'ast str,
    pub range: TextRange,
    pub line: usize,
    pub placement: Placement,
    pub in_brackets: bool,
    pub shebang: bool,
}

pub(crate) fn comments(ast: &Ast) -> Vec<Comment<'_>> {
    let lines = LineIndex::new(ast.source().as_bytes());
    let mut depth = 0_usize;
    let mut found = Vec::new();
    for token in ast.tokens() {
        if opens(token.kind) {
            depth += 1;
        } else if closes(token.kind) {
            depth = depth.saturating_sub(1);
        } else if token.kind == TokenKind::Comment {
            found.push(comment(ast, &lines, token.range, depth > 0));
        }
    }
    found
}

fn comment<'ast>(
    ast: &'ast Ast,
    lines: &LineIndex<'_>,
    range: TextRange,
    in_brackets: bool,
) -> Comment<'ast> {
    let position = lines.position(range.start);
    let text = ast.text(range);
    Comment {
        text,
        range,
        line: position.line,
        placement: placement(ast.source(), range.start),
        in_brackets,
        shebang: position.line == 1 && position.column == 1 && text.starts_with("#!"),
    }
}

fn placement(source: &str, start: usize) -> Placement {
    let before = source.get(..start).unwrap_or_default();
    match before.trim_end_matches([' ', '\t', '\x0c']).chars().last() {
        None | Some('\n' | '\r' | '\u{feff}') => Placement::OwnLine,
        Some(_) => Placement::Trailing,
    }
}

fn opens(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Lpar | TokenKind::Lsqb | TokenKind::Lbrace)
}

fn closes(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Rpar | TokenKind::Rsqb | TokenKind::Rbrace)
}
