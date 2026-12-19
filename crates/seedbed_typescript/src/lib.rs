#![no_std]

extern crate alloc;

mod scanner;
mod source;

pub use crate::scanner::scan_line_terminator_sequence;
pub use crate::source::{ByteStep, read_byte};
