#![no_std]

mod block;
mod input;
mod line;
mod whitespace;

pub use block::block_end;
pub use input::utf8::{decode_at, validate_utf8};
pub use input::{ByteStep, normalized_byte, read_character, source_start};
pub use line::{CommentStyle, line_comment, line_end};
pub use whitespace::whitespace_end;
