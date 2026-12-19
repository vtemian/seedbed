#![no_std]

extern crate alloc;

mod source;

pub use crate::source::{ByteStep, read_byte};
