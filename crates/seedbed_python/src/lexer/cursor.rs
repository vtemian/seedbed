use crate::error::LexError;

pub(crate) const FORM_FEED: u8 = 0x0c;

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

fn is_blank(byte: u8) -> bool {
    byte == b' ' || byte == b'\t' || byte == FORM_FEED
}

pub(crate) fn line_end_width(source: &[u8], pos: usize) -> usize {
    let byte = byte_at(source, pos);
    if byte == b'\r' && byte_at(source, pos + 1) == b'\n' {
        return 2;
    }
    if is_line_end(byte) {
        return 1;
    }
    0
}

pub(crate) fn continuation_end(source: &[u8], backslash: usize) -> Result<usize, LexError> {
    let width = line_end_width(source, backslash + 1);
    let end = backslash + 1 + width;
    if width == 0 || end >= source.len() {
        Err(LexError::UnexpectedByte { offset: backslash })
    } else {
        Ok(end)
    }
}

pub(crate) fn starts_gap(byte: u8) -> bool {
    is_blank(byte) || byte == b'\\'
}

fn skip_blank(source: &[u8], pos: usize) -> Result<usize, LexError> {
    if source[pos] == b'\\' {
        continuation_end(source, pos)
    } else {
        Ok(pos + 1)
    }
}

pub(crate) fn scan_blanks(source: &[u8], start: usize) -> Result<usize, LexError> {
    let mut pos = start;
    while pos < source.len() && starts_gap(source[pos]) {
        pos = skip_blank(source, pos)?;
    }
    Ok(pos)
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
    use super::{byte_at, scan_blanks, scan_comment};

    #[test]
    fn byte_at_is_zero_past_the_end() {
        assert_eq!(byte_at(b"ab", 1), b'b');
        assert_eq!(byte_at(b"ab", 2), 0);
    }

    #[test]
    fn scanners_stop_at_the_first_other_byte() {
        assert!(matches!(scan_blanks(b" \t\x0c x", 0), Ok(4)));
        assert!(matches!(scan_blanks(b" \\\r\n x", 0), Ok(5)));
        assert_eq!(scan_comment(b"# hi\nx", 0), 4);
    }

    #[test]
    fn scanners_stop_at_the_end_of_input() {
        assert!(matches!(scan_blanks(b"  ", 0), Ok(2)));
        assert!(scan_blanks(b" \\\n", 0).is_err());
        assert_eq!(scan_comment(b"# hi", 0), 4);
    }
}
