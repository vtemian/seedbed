#[derive(Clone, Copy)]
pub enum LexError {
    UnexpectedByte { offset: usize },
    TabInIndentation { offset: usize },
    InconsistentDedent { offset: usize },
    UnmatchedBracket { offset: usize },
    UnclosedBracket { offset: usize },
    TooManyNestedStrings { offset: usize },
    TooManyNestedFields { offset: usize },
}

#[derive(Clone, Copy)]
pub enum ParseError {
    InvalidSyntax,
    TooDeep { offset: usize },
    TooLarge,
}
