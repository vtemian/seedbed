#[derive(Clone, Copy)]
pub enum LexError {
    UnexpectedByte { offset: usize },
    NullByte { offset: usize },
    UnsupportedEncoding { offset: usize },
    InconsistentTabs { offset: usize },
    TooManyIndentLevels { offset: usize },
    IndentTooWide { offset: usize },
    InconsistentDedent { offset: usize },
    UnmatchedBracket { offset: usize },
    UnclosedBracket { offset: usize },
    TooManyNestedBrackets { offset: usize },
    TooManyNestedStrings { offset: usize },
    TooManyNestedFields { offset: usize },
}

#[derive(Clone, Copy)]
pub enum ParseError {
    InvalidSyntax { offset: usize },
    TooDeep { offset: usize },
    TooLarge,
}
