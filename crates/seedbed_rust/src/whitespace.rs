use crate::read_character;

fn whitespace(value: u32) -> bool {
    matches!(value, 9..=13 | 32 | 0x85 | 0x200E..=0x200F | 0x2028..=0x2029)
}

#[must_use]
pub fn whitespace_end(src: &[u8], mut pos: usize) -> usize {
    while let Ok(Some((value, next))) = read_character(src, pos) {
        if !whitespace(value) {
            break;
        }
        pos = next;
    }
    pos
}

#[cfg(test)]
mod tests {
    use super::{whitespace, whitespace_end};

    #[test]
    fn pattern_whitespace_over_every_scalar() {
        let accepted = "\t\n\x0B\x0C\r \u{85}\u{200E}\u{200F}\u{2028}\u{2029}";
        let mut bytes = [0; 5];
        for ch in char::MIN..=char::MAX {
            let yes = accepted.contains(ch);
            assert_eq!(whitespace(u32::from(ch)), yes);
            let len = ch.encode_utf8(&mut bytes[1..]).len();
            let end = if yes { len + 1 } else { 1 };
            assert_eq!(whitespace_end(&bytes[..=len], 1), end);
        }
        assert!(!whitespace(u32::MAX));
    }

    #[test]
    fn maximal_run_stops_at_nonspace_or_invalid_input() {
        let src = "x\r\r\n\u{85}\u{200E}\u{2029}\t\u{A0} ".as_bytes();
        assert_eq!(whitespace_end(src, 0), 0);
        assert_eq!(whitespace_end(src, 1), 13);
        assert_eq!(whitespace_end(src, 13), 13);
        assert_eq!(whitespace_end(src, 15), 16);
        assert_eq!(whitespace_end(src, 16), 16);
        assert_eq!(whitespace_end(src, usize::MAX), usize::MAX);
        assert_eq!(whitespace_end(b" \xC2", 0), 1);
        assert_eq!(whitespace_end(b"\r\n\xFF ", 0), 2);
        assert_eq!(whitespace_end(&[b' '; 8192], 0), 8192);
    }
}
