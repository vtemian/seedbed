use std::slice::Iter;

use seedbed_python::{TextRange, Token, TokenKind};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const EXTRANEOUS_PARENTHESES: Rule = Rule {
    name: "extraneous-parentheses",
    summary: "a second pair of parentheses",
    advice: "remove the inner parentheses",
    origin: Origin::Ruff("UP034"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut tokens = file.ast.tokens().iter();
    while let Some(token) = tokens.next() {
        if token.kind != TokenKind::Lpar {
            continue;
        }
        if let Some(range) = doubled(&mut tokens) {
            let message = "extraneous parentheses".to_owned();
            found.push_range(&file.place, range, message);
        }
    }
}

fn next_solid<'tokens>(tokens: &mut Iter<'tokens, Token>) -> Option<&'tokens Token> {
    tokens.find(|token| !is_trivia(token.kind))
}

fn is_trivia(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Comment | TokenKind::NonLogicalNewline)
}

fn doubled(tokens: &mut Iter<'_, Token>) -> Option<TextRange> {
    let open = next_solid(tokens).filter(|token| token.kind == TokenKind::Lpar)?;
    let close = closing(tokens)?;
    next_solid(tokens).filter(|token| token.kind == TokenKind::Rpar)?;
    Some(TextRange {
        start: open.range.start,
        end: close.end,
    })
}

fn closing(tokens: &mut Iter<'_, Token>) -> Option<TextRange> {
    let mut depth = 1_usize;
    let mut is_empty = true;
    loop {
        let token = tokens.next()?;
        if depth == 1 && matches!(token.kind, TokenKind::Comma | TokenKind::KwYield) {
            return None;
        }
        if matches!(
            token.kind,
            TokenKind::Lpar | TokenKind::Lbrace | TokenKind::Lsqb
        ) {
            depth += 1;
        } else if matches!(
            token.kind,
            TokenKind::Rpar | TokenKind::Rbrace | TokenKind::Rsqb
        ) {
            depth = depth.saturating_sub(1);
        }
        if depth == 0 {
            return (!is_empty).then_some(token.range);
        }
        is_empty &= is_trivia(token.kind);
    }
}
