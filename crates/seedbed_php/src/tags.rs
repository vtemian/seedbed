fn byte_is(source: &[u8], pos: usize, offset: usize, byte: u8) -> bool {
    if pos >= source.len() || offset >= source.len() - pos {
        return false;
    }
    source[pos + offset] == byte
}

fn newline_width(source: &[u8], pos: usize) -> usize {
    if byte_is(source, pos, 0, b'\r') {
        if byte_is(source, pos, 1, b'\n') { 2 } else { 1 }
    } else {
        usize::from(byte_is(source, pos, 0, b'\n'))
    }
}

#[must_use]
pub fn closing_width(source: &[u8], pos: usize) -> Option<usize> {
    if byte_is(source, pos, 0, b'?') && byte_is(source, pos, 1, b'>') {
        Some(2 + newline_width(source, pos + 2))
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::{byte_is, closing_width};

    #[test]
    fn consumes_only_the_first_line_ending() {
        for pair in u16::MIN..=u16::MAX {
            let [a, b] = pair.to_be_bytes();
            let width = match [a, b] {
                [b'\r', b'\n'] => 4,
                [b'\r' | b'\n', _] => 3,
                _ => 2,
            };
            assert_eq!(closing_width(&[0, b'?', b'>', a, b], 1), Some(width));
            let tag = if [a, b] == *b"?>" { Some(2) } else { None };
            assert_eq!(closing_width(&[a, b], 0), tag);
        }
    }

    #[test]
    fn lookahead_is_bounded_even_at_the_last_byte() {
        assert!(byte_is(b"x\0", 1, 0, 0));
        assert!(!byte_is(b"x\0", 1, usize::MAX, 0));
        assert!(!byte_is(b"x\0", usize::MAX, 1, 0));
        assert_eq!(closing_width(b"?>", usize::MAX), None);
        assert_eq!(closing_width(b"", 0), None);
        assert_eq!(closing_width(b"?", 0), None);
        assert_eq!(closing_width(b"?>\r", 0), Some(3));
        assert_eq!(closing_width(b"?>\n", 0), Some(3));
    }
}
