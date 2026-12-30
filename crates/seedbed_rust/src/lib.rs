#![no_std]

mod input;

pub use input::utf8::{decode_at, validate_utf8};
pub use input::{ByteStep, normalized_byte, read_character, source_start};
