use crate::Scalar;
use crate::identifier::peek;

pub(crate) fn whitespace(c: u32) -> bool {
    matches!(c, 9 | 10 | 32)
}

fn hex_digit(c: u32) -> Option<u32> {
    match c {
        48..=57 => Some(c - 48),
        65..=70 => Some(c - 55),
        97..=102 => Some(c - 87),
        _ => None,
    }
}

fn hex_tail(source: &[u8], mut pos: usize, mut value: u32) -> Scalar {
    let mut left = 5_usize;
    while left > 0 {
        let s = peek(source, pos);
        let Some(digit) = hex_digit(s.value) else {
            break;
        };
        value = value * 16 + digit;
        pos = s.next;
        left -= 1;
    }
    Scalar { value, next: pos }
}

fn escape_value(c: u32) -> u32 {
    if c == 0 || c > 0x10_FFFF || matches!(c, 0xD800..=0xDFFF) {
        0xFFFD
    } else {
        c
    }
}

#[must_use]
pub fn read_escaped(source: &[u8], pos: usize) -> Scalar {
    let first = peek(source, pos);
    let Some(d) = hex_digit(first.value) else {
        if first.value == 0 {
            return Scalar {
                value: 0xFFFD,
                next: pos,
            };
        }
        return first;
    };
    let raw = hex_tail(source, first.next, d);
    let last = peek(source, raw.next);
    Scalar {
        value: escape_value(raw.value),
        next: if whitespace(last.value) {
            last.next
        } else {
            raw.next
        },
    }
}

#[cfg(test)]
mod tests {
    use super::{hex_digit, read_escaped};

    fn escape(text: &[u8]) -> (u32, usize) {
        let s = read_escaped(text, 1);
        (s.value, s.next)
    }

    #[test]
    fn escape_boundaries() {
        for byte in 0..=u8::MAX {
            assert_eq!(hex_digit(u32::from(byte)), char::from(byte).to_digit(16));
        }
        assert_eq!(escape(b"\\000061b"), (97, 7));
        assert_eq!(escape(b"\\61\r\n "), (97, 5));
        assert_eq!(escape(b"\\10fFff\x0c."), (0x10_FFFF, 8));
        assert_eq!(escape(b"\\)"), (41, 2));
        assert_eq!(escape("\\🌱".as_bytes()), (0x1F331, 5));
    }

    #[test]
    fn replacement_after_consuming_the_escape() {
        assert_eq!(escape(b"\\0  "), (0xFFFD, 3));
        assert_eq!(escape(b"\\d800"), (0xFFFD, 5));
        assert_eq!(escape(b"\\110000"), (0xFFFD, 7));
        assert_eq!(escape(b"\\ffffff\t"), (0xFFFD, 8));
        assert_eq!(escape(b"\\\xed\xa0\x80"), (0xFFFD, 2));
        assert_eq!(escape(b"\\"), (0xFFFD, 1));
    }
}
