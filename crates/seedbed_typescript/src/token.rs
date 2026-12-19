use alloc::vec::Vec;

use crate::text::Span;

#[derive(Clone, Copy)]
pub enum TriviaKind {
    Space,
    LineTerminator,
    LineComment,
    BlockComment { has_line_break: bool },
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
