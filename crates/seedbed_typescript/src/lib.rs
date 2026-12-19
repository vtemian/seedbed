#![no_std]

extern crate alloc;

mod error;
mod scanner;
mod source;
mod text;
mod token;

pub use crate::error::LexError;
pub use crate::scanner::scan_line_terminator_sequence;
pub use crate::scanner::trivia::{scan_leading, scan_trivia};
pub use crate::source::{ByteStep, read_byte};
pub use crate::text::Span;
pub use crate::token::{Trivia, TriviaKind};
