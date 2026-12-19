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
