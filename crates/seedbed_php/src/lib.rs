#![no_std]

extern crate alloc;

pub mod initial;
mod tags;
mod whitespace;

pub use crate::tags::{Opening, closing_width, html_end, opening};
pub use crate::whitespace::whitespace_end;

#[must_use]
pub fn read_byte(source: &[u8], pos: usize) -> Option<u8> {
    if pos < source.len() {
        Some(source[pos])
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::read_byte;

    #[test]
    fn every_byte_is_data() {
        for value in u8::MIN..=u8::MAX {
            let source = [0, value];
            assert_eq!(read_byte(&source, 0), Some(0));
            assert_eq!(read_byte(&source, 1), Some(value));
        }
    }

    #[test]
    fn out_of_bounds_is_absent() {
        assert_eq!(read_byte(b"", 0), None);
        assert_eq!(read_byte(b"<?php", 5), None);
        assert_eq!(read_byte(b"<?php", usize::MAX), None);
    }
}
