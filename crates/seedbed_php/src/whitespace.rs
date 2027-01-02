pub(crate) fn space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\n' | b'\r')
}

#[must_use]
pub fn whitespace_end(source: &[u8], mut pos: usize) -> usize {
    while pos < source.len() {
        if !space(source[pos]) {
            break;
        }
        pos += 1;
    }
    pos
}

#[must_use]
pub fn blanks_end(source: &[u8], mut pos: usize) -> usize {
    while pos < source.len() {
        let b = source[pos];
        if b != b' ' && b != b'\t' {
            break;
        }
        pos += 1;
    }
    pos
}

#[cfg(test)]
mod tests {
    use super::{blanks_end, whitespace_end};

    #[test]
    fn spaces_and_tabs_only() {
        for pair in u16::MIN..=u16::MAX {
            let [a, b] = pair.to_be_bytes();
            let source = [0, a, b, b'\t', b'\r'];
            let expected = if !b" \t".contains(&a) {
                1
            } else if b" \t".contains(&b) {
                4
            } else {
                2
            };
            assert_eq!(blanks_end(&source, 1), expected);
        }
        assert_eq!(blanks_end(b" \t ", 0), 3);
        assert_eq!(blanks_end(b" \t ", 3), 3);
        assert_eq!(blanks_end(b" ", usize::MAX), usize::MAX);
    }

    #[test]
    fn consumes_only_php_whitespace() {
        for pair in u16::MIN..=u16::MAX {
            let [a, b] = pair.to_be_bytes();
            let source = [0, a, b, b'\n', b'?'];
            let expected = if !b" \t\r\n".contains(&a) {
                1
            } else if b" \t\r\n".contains(&b) {
                4
            } else {
                2
            };
            assert_eq!(whitespace_end(&source, 1), expected);
        }
    }

    #[test]
    fn preserves_non_whitespace_and_eof() {
        assert_eq!(whitespace_end(b" \t\r\n", 0), 4);
        assert_eq!(whitespace_end(b" \x0b\x0c", 0), 1);
        assert_eq!(whitespace_end(b"\x0c", 0), 0);
        assert_eq!(whitespace_end(b" ", 1), 1);
        assert_eq!(whitespace_end(b"", usize::MAX), usize::MAX);
    }
}
