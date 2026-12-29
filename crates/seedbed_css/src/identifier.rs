use crate::{Scalar, read_scalar};

pub(crate) fn peek(source: &[u8], pos: usize) -> Scalar {
    match read_scalar(source, pos) {
        Some(s) => s,
        None => Scalar {
            value: 0,
            next: pos,
        },
    }
}

fn between(lo: u32, c: u32, hi: u32) -> bool {
    lo <= c && c <= hi
}

fn wide_start(c: u32) -> bool {
    (c == 0xB7)
        | between(0xC0, c, 0xD6)
        | between(0xD8, c, 0xF6)
        | between(0xF8, c, 0x37D)
        | between(0x37F, c, 0x1FFF)
        | between(0x200C, c, 0x200D)
        | between(0x203F, c, 0x2040)
        | between(0x2070, c, 0x218F)
        | between(0x2C00, c, 0x2FEF)
        | between(0x3001, c, 0xD7FF)
        | between(0xF900, c, 0xFDCF)
        | between(0xFDF0, c, 0xFFFD)
        | between(0x1_0000, c, 0x10_FFFF)
}

pub(crate) fn name_start(c: u32) -> bool {
    if c < 128 {
        matches!(c, 95 | 65..=90 | 97..=122)
    } else {
        wide_start(c)
    }
}

pub(crate) fn valid_escape(source: &[u8], first: Scalar) -> bool {
    first.value == 92 && peek(source, first.next).value != 10
}

fn initial(source: &[u8], first: Scalar) -> bool {
    name_start(first.value) || valid_escape(source, first)
}

#[must_use]
pub fn starts_identifier(source: &[u8], pos: usize) -> bool {
    let first = peek(source, pos);
    if first.value == 45 {
        let second = peek(source, first.next);
        second.value == 45 || initial(source, second)
    } else {
        initial(source, first)
    }
}

#[cfg(test)]
mod tests {
    use super::{name_start, starts_identifier};

    #[test]
    fn identifier_lookahead() {
        for text in ["a", "_", "-->", "-_", "-\\1", "\\", "\\\0", "\0", "·", "🌱"] {
            assert!(starts_identifier(text.as_bytes(), 0), "{text:?}");
        }
        for text in [
            "", "-", "-1", "3", "\\\r\n", "-\\\x0c", "\\\n", "\u{a0}", "×",
        ] {
            assert!(!starts_identifier(text.as_bytes(), 0), "{text:?}");
        }
        assert!(starts_identifier(b".\xc2", 1));
        assert!(!starts_identifier(b"x", usize::MAX));
    }

    #[test]
    fn non_ascii_boundaries() {
        for c in [0x37D, 0x37F, 0x200C, 0x200D, 0x3001, 0xFFFD, 0x10_FFFF] {
            assert!(name_start(c));
        }
        for c in [0x37E, 0x200B, 0x200E, 0x3000, 0xD800, 0xFFFE, 0x11_0000] {
            assert!(!name_start(c));
        }
    }
}
