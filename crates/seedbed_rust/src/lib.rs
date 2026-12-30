#![no_std]

mod block;
mod input;
mod line;
mod shebang;
mod trivia;
mod whitespace;

pub use block::{BlockError, block_comment, block_end};
pub use input::utf8::{decode_at, validate_utf8};
pub use input::{ByteStep, normalized_byte, read_character, source_start};
pub use line::{CommentStyle, first_bare_cr, line_comment, line_end};
pub use shebang::source_prefix;
pub use trivia::trivia_end;
pub use whitespace::whitespace_end;
