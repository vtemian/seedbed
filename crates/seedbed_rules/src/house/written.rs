use std::collections::HashMap;

use seedbed_python::{NodeId, Token, TokenKind};
use seedbed_python_ast::{Ast, Constant};

#[derive(Default)]
struct Written {
    text: String,
    groups: Vec<usize>,
    last: Option<(TokenKind, usize)>,
}

impl Written {
    fn push(&mut self, token: &Token, text: &str, end: usize) {
        self.track(token.kind);
        if let Some((previous, previous_end)) = self.last {
            let glued = is_opening(previous)
                || is_closing(token.kind)
                || matches!(token.kind, TokenKind::Comma | TokenKind::Dot)
                || previous == TokenKind::Dot;
            if token.range.start > previous_end && !glued {
                self.text.push(' ');
            }
        }
        self.text.push_str(text);
        self.last = Some((token.kind, end));
    }

    fn track(&mut self, kind: TokenKind) {
        if is_opening(kind) {
            self.groups.push(0);
        } else if kind == TokenKind::Comma {
            if let Some(commas) = self.groups.last_mut() {
                *commas += 1;
            }
        } else if is_closing(kind) {
            let commas = self.groups.pop().unwrap_or_default();
            let trailing = self.last.is_some_and(|(last, _)| last == TokenKind::Comma);
            if trailing && commas > 1 && self.text.ends_with(',') {
                self.text.truncate(self.text.len() - 1);
            }
        }
    }
}

#[must_use]
pub fn written(ast: &Ast, annotation: NodeId) -> String {
    let range = ast.range(annotation);
    let strings = strings(ast, annotation);
    let tokens = ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < range.start);
    let inside = tokens[first..]
        .iter()
        .take_while(|token| token.range.start < range.end);
    let mut shown = Written::default();
    let mut read = range.start;
    for token in inside {
        let skipped = matches!(
            token.kind,
            TokenKind::Comment | TokenKind::NonLogicalNewline
        );
        if skipped || token.range.start < read {
            continue;
        }
        if let Some((end, quoted)) = strings.get(&token.range.start)
            && token.kind == TokenKind::String
        {
            shown.push(token, quoted, *end);
            read = *end;
            continue;
        }
        shown.push(token, ast.text(token.range), token.range.end);
    }
    shown.text
}

fn strings(ast: &Ast, annotation: NodeId) -> HashMap<usize, (usize, String)> {
    let mut found = HashMap::new();
    let mut waiting = vec![annotation];
    while let Some(node) = waiting.pop() {
        if let Some(Constant::Text(text)) = ast.constant(node) {
            let range = ast.range(node);
            found.insert(range.start, (range.end, quoted(&text)));
        }
        waiting.extend(ast.children(node));
    }
    found
}

fn quoted(text: &str) -> String {
    let double = text.contains('\'') && !text.contains('"');
    let quote = if double { '"' } else { '\'' };
    let mut shown = String::from(quote);
    for character in text.chars() {
        if character == quote || character == '\\' {
            shown.push('\\');
            shown.push(character);
        } else if character.is_control() {
            shown.extend(character.escape_default());
        } else {
            shown.push(character);
        }
    }
    shown.push(quote);
    shown
}

fn is_opening(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Lpar | TokenKind::Lsqb | TokenKind::Lbrace)
}

fn is_closing(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Rpar | TokenKind::Rsqb | TokenKind::Rbrace)
}
