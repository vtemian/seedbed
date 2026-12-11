pub(crate) fn byte_at(source: &[u8], pos: usize) -> u8 {
    if pos < source.len() { source[pos] } else { 0 }
}

pub(crate) fn is_name_start(byte: u8) -> bool {
    matches!(byte, b'a'..=b'z' | b'A'..=b'Z' | b'_')
}

#[expect(
    clippy::manual_is_ascii_check,
    reason = "Aeneas has no model for is_ascii_digit"
)]
pub(crate) fn is_digit(byte: u8) -> bool {
    matches!(byte, b'0'..=b'9')
}

pub(crate) fn is_name_continue(byte: u8) -> bool {
    is_name_start(byte) || is_digit(byte)
}

pub(crate) fn is_line_end(byte: u8) -> bool {
    byte == b'\n' || byte == b'\r'
}

pub(crate) fn scan_name(source: &[u8], start: usize) -> usize {
    let mut pos = start;
    while pos < source.len() && is_name_continue(source[pos]) {
        pos += 1;
    }
    pos
}

pub(crate) fn scan_digits(source: &[u8], start: usize) -> usize {
    let mut pos = start;
    while pos < source.len() && is_digit(source[pos]) {
        pos += 1;
    }
    pos
}

pub(crate) fn scan_spaces(source: &[u8], start: usize) -> usize {
    let mut pos = start;
    while pos < source.len() && source[pos] == b' ' {
        pos += 1;
    }
    pos
}

pub(crate) fn scan_comment(source: &[u8], start: usize) -> usize {
    let mut pos = start;
    while pos < source.len() && !is_line_end(source[pos]) {
        pos += 1;
    }
    pos
}

#[cfg(test)]
mod tests {
    use super::{byte_at, scan_comment, scan_digits, scan_name, scan_spaces};

    #[test]
    fn byte_at_is_zero_past_the_end() {
        assert_eq!(byte_at(b"ab", 1), b'b');
        assert_eq!(byte_at(b"ab", 2), 0);
    }

    #[test]
    fn scanners_stop_at_the_first_other_byte() {
        assert_eq!(scan_name(b"ab_1 = 2", 0), 4);
        assert_eq!(scan_digits(b"123+4", 0), 3);
        assert_eq!(scan_spaces(b"   x", 0), 3);
        assert_eq!(scan_comment(b"# hi\nx", 0), 4);
    }

    #[test]
    fn scanners_stop_at_the_end_of_input() {
        assert_eq!(scan_name(b"abc", 1), 3);
        assert_eq!(scan_digits(b"7", 1), 1);
        assert_eq!(scan_spaces(b"  ", 0), 2);
        assert_eq!(scan_comment(b"# hi", 0), 4);
    }
}
