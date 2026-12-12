use std::env;
use std::fs;
use std::process::ExitCode;

use seedbed_python::{LexError, tokenize};

fn offset(error: LexError) -> usize {
    match error {
        LexError::UnexpectedByte { offset }
        | LexError::NullByte { offset }
        | LexError::UnsupportedEncoding { offset }
        | LexError::InconsistentTabs { offset }
        | LexError::TooManyIndentLevels { offset }
        | LexError::IndentTooWide { offset }
        | LexError::InconsistentDedent { offset }
        | LexError::UnmatchedBracket { offset }
        | LexError::UnclosedBracket { offset }
        | LexError::TooManyNestedBrackets { offset }
        | LexError::TooManyNestedStrings { offset }
        | LexError::TooManyNestedFields { offset } => offset,
    }
}

#[expect(clippy::print_stdout, reason = "this example exists to print tokens")]
fn main() -> ExitCode {
    let Some(path) = env::args().nth(1) else {
        return ExitCode::from(2);
    };
    let Ok(source) = fs::read(&path) else {
        return ExitCode::from(2);
    };
    match tokenize(&source) {
        Ok(tokens) => {
            for token in &tokens {
                println!(
                    "{} {} {}",
                    token.kind.name(),
                    token.range.start,
                    token.range.end
                );
            }
            ExitCode::SUCCESS
        }
        Err(error) => {
            println!("error {}", offset(error));
            ExitCode::FAILURE
        }
    }
}
