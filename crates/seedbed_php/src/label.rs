use crate::tags::byte_is;

pub(crate) fn label_byte(b: u8, digits: bool) -> bool {
    match b {
        b'A'..=b'Z' | b'a'..=b'z' | b'_' | 0x80..=0xff => true,
        b'0'..=b'9' => digits,
        _ => false,
    }
}

pub(crate) fn tail_end(source: &[u8], mut pos: usize) -> usize {
    while pos < source.len() {
        if !label_byte(source[pos], true) {
            break;
        }
        pos += 1;
    }
    pos
}

#[must_use]
pub fn label_end(source: &[u8], pos: usize) -> Option<usize> {
    if pos >= source.len() || !label_byte(source[pos], false) {
        return None;
    }
    Some(tail_end(source, pos + 1))
}

#[must_use]
pub fn variable_end(source: &[u8], pos: usize) -> Option<usize> {
    if byte_is(source, pos, 0, b'$') {
        label_end(source, pos + 1)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::{label_end, variable_end};

    #[test]
    fn first_and_later_bytes() {
        for pair in u16::MIN..=u16::MAX {
            let [a, b] = pair.to_be_bytes();
            let source = [0, b'$', a, b, b'9', b'\\'];
            let expected = if a.is_ascii() && !a.is_ascii_alphabetic() && a != b'_' {
                None
            } else if b.is_ascii() && !b.is_ascii_alphanumeric() && b != b'_' {
                Some(3)
            } else {
                Some(5)
            };
            assert_eq!(label_end(&source, 2), expected);
            assert_eq!(variable_end(&source, 1), expected);
        }
    }

    #[test]
    fn dollars_and_boundaries() {
        assert_eq!(variable_end(b"$$x", 0), None);
        assert_eq!(variable_end(b"$$x", 1), Some(3));
        assert_eq!(variable_end(b"$", 0), None);
        assert_eq!(variable_end(b"$a", usize::MAX), None);
        assert_eq!(label_end(b"\xff_8\0", 0), Some(3));
        assert_eq!(label_end(b"0a", 0), None);
        assert_eq!(label_end(b"", 0), None);
        assert_eq!(label_end(b"a", usize::MAX), None);
    }
}
