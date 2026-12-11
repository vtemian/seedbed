use crate::text::TextRange;

#[derive(Clone, Copy)]
pub enum TokenKind {
    EndOfFile,
    Newline,
    NonLogicalNewline,
    Indent,
    Dedent,
    Comment,
    Name,
    Number,
    Lpar,
    Rpar,
    Lsqb,
    Rsqb,
    Lbrace,
    Rbrace,
    Colon,
    Comma,
    Dot,
    Plus,
    Minus,
    Star,
    Slash,
    Equal,
    EqEqual,
}

impl TokenKind {
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::EndOfFile => "EndOfFile",
            Self::Newline => "Newline",
            Self::NonLogicalNewline => "NonLogicalNewline",
            Self::Indent => "Indent",
            Self::Dedent => "Dedent",
            Self::Comment => "Comment",
            Self::Name => "Name",
            Self::Number => "Number",
            Self::Lpar => "Lpar",
            Self::Rpar => "Rpar",
            Self::Lsqb => "Lsqb",
            Self::Rsqb => "Rsqb",
            Self::Lbrace => "Lbrace",
            Self::Rbrace => "Rbrace",
            Self::Colon => "Colon",
            Self::Comma => "Comma",
            Self::Dot => "Dot",
            Self::Plus => "Plus",
            Self::Minus => "Minus",
            Self::Star => "Star",
            Self::Slash => "Slash",
            Self::Equal => "Equal",
            Self::EqEqual => "EqEqual",
        }
    }
}

#[derive(Clone, Copy)]
pub struct Token {
    pub kind: TokenKind,
    pub range: TextRange,
}
