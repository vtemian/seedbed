use alloc::vec::Vec;

use crate::text::Span;

#[derive(Clone, Copy)]
pub enum TriviaKind {
    Space,
    LineTerminator,
    LineComment,
    BlockComment { has_line_break: bool },
    Hashbang,
}

#[derive(Clone, Copy)]
pub struct Trivia {
    pub kind: TriviaKind,
    pub span: Span,
}

#[derive(Clone, Copy)]
pub enum Mode {
    Ts,
    Tsx,
}

#[derive(Clone, Copy)]
pub enum Goal {
    Normal,
    Regex,
    TypeDelimiter,
    JsxTag,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TokenKind {
    Identifier,
    Integer,
    Regex,
    KwConst,
    KwIf,
    KwNumber,
    LeftParen,
    RightParen,
    LeftBrace,
    RightBrace,
    Less,
    Greater,
    Comma,
    Colon,
    Semicolon,
    Dot,
    Equal,
    Arrow,
    Slash,
    RightShift,
    LessSlash,
    Eof,
}

pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
    pub leading: Vec<Trivia>,
    pub goal: Goal,
}

impl Token {
    #[must_use]
    pub fn preceding_line_break(&self) -> bool {
        let mut i = 0;
        while i < self.leading.len() {
            let has_break = match self.leading[i].kind {
                TriviaKind::LineTerminator => true,
                TriviaKind::BlockComment { has_line_break } => has_line_break,
                TriviaKind::Space | TriviaKind::LineComment | TriviaKind::Hashbang => false,
            };
            if has_break {
                return true;
            }
            i += 1;
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::{Goal, Span, Token, TokenKind, Trivia, TriviaKind};

    #[test]
    fn hashbang_needs_a_separate_terminator_for_a_line_break() {
        let mut token = Token {
            kind: TokenKind::Eof,
            span: Span { start: 2, stop: 2 },
            leading: alloc::vec![Trivia {
                kind: TriviaKind::Hashbang,
                span: Span { start: 0, stop: 2 },
            }],
            goal: Goal::Normal,
        };
        assert!(!token.preceding_line_break());
        token.leading.push(Trivia {
            kind: TriviaKind::LineTerminator,
            span: Span { start: 2, stop: 4 },
        });
        token.span = Span { start: 4, stop: 4 };
        assert!(token.preceding_line_break());
    }
}
