pub(crate) mod utf8;

pub struct ByteStep {
    pub value: u8,
    pub next: usize,
}

fn read_byte(src: &[u8], pos: usize) -> Option<ByteStep> {
    if pos < src.len() {
        Some(ByteStep {
            value: src[pos],
            next: pos + 1,
        })
    } else {
        None
    }
}

#[must_use]
pub fn normalized_byte(src: &[u8], pos: usize) -> Option<ByteStep> {
    match read_byte(src, pos) {
        None => None,
        Some(first) => {
            if first.value == b'\r'
                && let Some(second) = read_byte(src, first.next)
                && second.value == b'\n'
            {
                return Some(second);
            }
            Some(first)
        }
    }
}

pub fn source_start(src: &[u8]) -> Result<usize, usize> {
    if let Err(pos) = utf8::validate_utf8(src) {
        Err(pos)
    } else if let Some((value, width)) = utf8::decode_at(src, 0)
        && value == 0xFEFF
    {
        Ok(width)
    } else {
        Ok(0)
    }
}

pub fn read_character(src: &[u8], pos: usize) -> Result<Option<(u32, usize)>, usize> {
    if pos == src.len() {
        return Ok(None);
    }
    let Some((value, width)) = utf8::decode_at(src, pos) else {
        return Err(pos);
    };
    let next = pos + width;
    if value == 13
        && let Some(byte) = read_byte(src, next)
        && byte.value == 10
    {
        return Ok(Some((10, byte.next)));
    }
    Ok(Some((value, next)))
}

#[cfg(test)]
mod tests {
    use super::{ByteStep, normalized_byte, read_byte, read_character, source_start};

    #[test]
    fn validate_then_skip_only_the_initial_bom() {
        assert_eq!(source_start(b""), Ok(0));
        assert_eq!(source_start(b"\xEF\xBB"), Err(0));
        assert_eq!(source_start(b"\xEF\xBB\xBF\x80"), Err(3));
        assert_eq!(source_start(b"\xEF\xBB\xBF"), Ok(3));
        assert_eq!(source_start(" \u{feff}".as_bytes()), Ok(0));
        assert_eq!(source_start("\u{fffe}".as_bytes()), Ok(0));
        assert_eq!(source_start("\u{feff}\u{feff}".as_bytes()), Ok(3));
    }

    #[test]
    fn normalized_scalars_keep_original_offsets() {
        let src = "λ\r\r\n\n😀\0\r".as_bytes();
        let mut pos = 0;
        for expected in [
            (955, 2),
            (13, 3),
            (10, 5),
            (10, 6),
            (0x1F600, 10),
            (0, 11),
            (13, 12),
        ] {
            assert_eq!(read_character(src, pos), Ok(Some(expected)));
            pos = expected.1;
        }
        assert_eq!(read_character(src, pos), Ok(None));
        assert_eq!(read_character(src, pos + 1), Err(pos + 1));
        assert_eq!(read_character(src, usize::MAX), Err(usize::MAX));
        assert_eq!(read_character(src, 1), Err(1));
        assert_eq!(read_character(b"\r\xFF", 0), Ok(Some((13, 1))));
        assert_eq!(read_character(b"\r\xFF", 1), Err(1));
        let marked = "\u{feff}\u{feff}".as_bytes();
        let first = source_start(marked).expect("valid BOM pair");
        assert_eq!(read_character(marked, first), Ok(Some((0xFEFF, 6))));
    }

    #[test]
    fn only_a_crlf_pair_changes_the_first_byte() {
        for pair in u16::MIN..=u16::MAX {
            let src @ [a, b] = pair.to_be_bytes();
            let expected = if src == *b"\r\n" { (b'\n', 2) } else { (a, 1) };
            assert!(matches!(read_byte(&src, 0), Some(ByteStep { value, next: 1 }) if value == a));
            assert!(matches!(normalized_byte(&src, 0), Some(s) if (s.value, s.next) == expected));
            assert!(
                matches!(normalized_byte(&src, 1), Some(ByteStep { value, next: 2 }) if value == b)
            );
        }
    }

    #[test]
    fn normalization_is_single_pass_and_keeps_raw_offsets() {
        let src = b"\r\r\n\n\0\r";
        let mut pos = 0;
        for (byte, end) in [(13, 1), (10, 3), (10, 4), (0, 5), (13, 6)] {
            let step = normalized_byte(src, pos).expect("missing normalized byte");
            assert_eq!((step.value, step.next), (byte, end));
            pos = step.next;
        }
        assert!(normalized_byte(src, pos).is_none());
        assert!(normalized_byte(src, usize::MAX).is_none());
        assert!(normalized_byte(b"", 0).is_none());
    }
}
