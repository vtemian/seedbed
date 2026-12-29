#![no_std]

mod input;

pub use input::utf8::decode_at;
pub use input::{ByteStep, normalized_byte};
