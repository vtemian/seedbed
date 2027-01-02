#![no_std]

extern crate alloc;

mod cast;
mod comment;
pub mod initial;
mod keyword;
mod keywords;
mod label;
mod lookahead;
mod name;
mod operators;
mod projection;
mod punctuation;
mod tags;
mod whitespace;
mod word;

pub use crate::cast::{Cast, CastStatus, read_cast};
pub use crate::comment::{Comment, read_comment};
pub use crate::keyword::{after_visibility, keyword_candidate};
pub use crate::label::{label_end, variable_end};
pub use crate::lookahead::{after_ampersand, after_enum, after_yield};
pub use crate::name::{Name, NameShape, read_name};
pub use crate::punctuation::read_punctuation;
pub use crate::tags::{Opening, closing_width, html_end, opening};
pub use crate::whitespace::{blanks_end, whitespace_end};
pub use crate::word::read_word;

#[must_use]
pub fn project_kind(kind: u16) -> Option<u8> {
    if kind >= 413 {
        return Some(2);
    }
    let symbol = projection::PROJECTED[usize::from(kind)];
    if symbol == u8::MAX {
        None
    } else {
        Some(symbol)
    }
}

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
    use super::{project_kind, read_byte};

    #[test]
    fn every_external_number() {
        let mut symbols = [Some(2); 413];
        for line in include_str!("../grammar/symbols.tsv").lines().skip(1) {
            let mut fields = line.split('\t');
            let symbol = fields.next().unwrap();
            let token = fields.nth(2).unwrap();
            if token != "-" {
                symbols[token.parse::<usize>().unwrap()] = Some(symbol.parse::<u8>().unwrap());
            }
        }
        for id in u16::MIN..=u16::MAX {
            let expected = match id {
                392..=394 | 397 => None,
                395 => Some(52),
                396 => Some(176),
                413.. => Some(2),
                _ => symbols[usize::from(id)],
            };
            assert_eq!(project_kind(id), expected, "external token {id}");
        }
    }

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
