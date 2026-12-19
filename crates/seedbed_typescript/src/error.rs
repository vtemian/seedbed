#[derive(Clone, Copy)]
pub enum LexError {
    InvalidPosition { offset: usize },
    UnexpectedByte { offset: usize },
    UnterminatedComment { offset: usize },
    UnterminatedRegex { offset: usize },
    LeadingZero { offset: usize },
}

#[derive(Clone, Copy)]
pub enum ParseError {
    Miss,
    Lexical(LexError),
    Exhausted,
    TooLarge,
}
