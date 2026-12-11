#![no_std]

extern crate alloc;

mod error;
mod lexer;
mod text;
mod token;

pub use error::LexError;
pub use lexer::tokenize;
pub use text::TextRange;
pub use token::{Token, TokenKind};
