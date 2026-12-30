pub(crate) fn byte_is(source: &[u8], pos: usize, offset: usize, byte: u8) -> bool {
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

pub enum Opening {
    Php,
    Echo,
}

fn php_word(source: &[u8], pos: usize) -> bool {
    (byte_is(source, pos, 2, b'P') | byte_is(source, pos, 2, b'p'))
        & (byte_is(source, pos, 3, b'H') | byte_is(source, pos, 3, b'h'))
        & (byte_is(source, pos, 4, b'P') | byte_is(source, pos, 4, b'p'))
}

fn tag_gap(source: &[u8], pos: usize) -> Option<usize> {
    if pos >= source.len() {
        return Some(0);
    }
    if byte_is(source, pos, 0, b' ') | byte_is(source, pos, 0, b'\t') {
        return Some(1);
    }
    let width = newline_width(source, pos);
    if width == 0 { None } else { Some(width) }
}

#[must_use]
#[expect(clippy::manual_map, reason = "The verified subset excludes closures")]
pub fn opening(source: &[u8], pos: usize) -> Option<(Opening, usize)> {
    if !byte_is(source, pos, 0, b'<') || !byte_is(source, pos, 1, b'?') {
        return None;
    }
    if byte_is(source, pos, 2, b'=') {
        return Some((Opening::Echo, 3));
    }
    if !php_word(source, pos) {
        return None;
    }
    match tag_gap(source, pos + 5) {
        Some(width) => Some((Opening::Php, 5 + width)),
        None => None,
    }
}

#[must_use]
pub fn html_end(source: &[u8], mut pos: usize) -> usize {
    while pos < source.len() {
        if source[pos] == b'<' && opening(source, pos).is_some() {
            break;
        }
        pos += 1;
    }
    pos
}

#[cfg(test)]
mod tests {
    use super::{Opening, byte_is, closing_width, html_end, opening};

    #[test]
    fn html_stops_at_the_first_opening() {
        let source = b"\xff\0<?phpX<<?=1?>B<?PHP";
        assert_eq!(html_end(source, 0), 9);
        assert_eq!(html_end(source, 8), 9);
        assert_eq!(html_end(source, 9), 9);
        assert_eq!(html_end(source, 15), 16);
        assert_eq!(html_end(source, 17), source.len());
        assert_eq!(html_end(source, source.len()), source.len());
        assert_eq!(html_end(source, usize::MAX), usize::MAX);
        assert_eq!(html_end(b"", 0), 0);
        for miss in [b"<?xhp", b"<?pxp", b"<?phx"] {
            assert_eq!(html_end(miss, 0), miss.len());
        }
    }

    #[test]
    fn html_preserves_arbitrary_bytes_and_truncated_openings() {
        for pair in u16::MIN..=u16::MAX {
            let [a, b] = pair.to_be_bytes();
            let source = [a, b, b'<', b'?', b'p', b'h'];
            assert_eq!(html_end(&source, 0), source.len());
            assert_eq!(html_end(&[a, b, b'<', b'?', b'='], 0), 2);
        }
    }

    #[test]
    fn long_tag_requires_a_separator_or_eof() {
        for word in [
            b"php", b"phP", b"pHp", b"pHP", b"Php", b"PhP", b"PHp", b"PHP",
        ] {
            let [p, h, q] = *word;
            let mut source = [0, b'<', b'?', p, h, q, 0, b'\n'];
            assert!(matches!(opening(&source[..6], 1), Some((Opening::Php, 5))));
            for byte in u8::MIN..=u8::MAX {
                source[6] = byte;
                let expected = match byte {
                    b'\r' => Some(7),
                    b' ' | b'\t' | b'\n' => Some(6),
                    _ => None,
                };
                let result = opening(&source, 1);
                assert!(!matches!(result, Some((Opening::Echo, _))));
                assert_eq!(result.map(|(_, n)| n), expected);
            }
        }
        assert!(matches!(opening(b"<?php\r", 0), Some((Opening::Php, 6))));
    }

    #[test]
    fn echo_has_no_gap_and_short_tags_are_off() {
        assert!(matches!(opening(b"x<?= ", 1), Some((Opening::Echo, 3))));
        for input in [
            b"".as_slice(),
            b"<",
            b"<?",
            b"<?p",
            b"<?ph",
            b"<?xml",
            b"<php",
            b"<? php",
        ] {
            assert!(opening(input, 0).is_none());
        }
        assert!(opening(b"<?=", usize::MAX).is_none());
    }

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
