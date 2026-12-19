mod run;
pub(crate) mod trivia;

use crate::source::read_byte;

#[must_use]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub fn scan_line_terminator_sequence(bytes: &[u8], pos: usize) -> Option<usize> {
    let Some(first) = read_byte(bytes, pos) else {
        return None;
    };
    if first.value == b'\n' {
        return Some(first.next);
    }
    if first.value == b'\r' {
        let Some(second) = read_byte(bytes, first.next) else {
            return Some(first.next);
        };
        return if second.value == b'\n' {
            Some(second.next)
        } else {
            Some(first.next)
        };
    }
    if first.value == 0xe2 {
        let Some(second) = read_byte(bytes, first.next) else {
            return None;
        };
        if second.value == 0x80 {
            let Some(third) = read_byte(bytes, second.next) else {
                return None;
            };
            if third.value == 0xa8 || third.value == 0xa9 {
                return Some(third.next);
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::scan_line_terminator_sequence;

    #[test]
    fn longest_line_end_at_each_offset() {
        let bytes = "a\r\n\r\r\u{2028}\u{2029}\n".as_bytes();
        let ends = [
            None,
            Some(3),
            Some(3),
            Some(4),
            Some(5),
            Some(8),
            None,
            None,
            Some(11),
            None,
            None,
            Some(12),
            None,
        ];
        for (pos, expected) in ends.iter().enumerate() {
            assert_eq!(scan_line_terminator_sequence(bytes, pos), *expected);
        }
        assert_eq!(scan_line_terminator_sequence(bytes, usize::MAX), None);
    }

    #[test]
    fn incomplete_or_other_sequences_do_not_match() {
        for bytes in [
            &b"\xe2"[..],
            b"\xe2\x80",
            b"\xe2\x81\xa8",
            b"\xe2\x80\xaa",
            b"\0",
        ] {
            assert_eq!(scan_line_terminator_sequence(bytes, 0), None);
        }
    }
}
