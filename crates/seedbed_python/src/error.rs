#[derive(Clone, Copy)]
pub enum LexError {
    UnexpectedByte { offset: usize },
    TabInIndentation { offset: usize },
    InconsistentDedent { offset: usize },
    UnmatchedBracket { offset: usize },
    UnclosedBracket { offset: usize },
}
