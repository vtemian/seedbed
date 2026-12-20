use super::digits::Radix;
use super::{match_byte, scan_line_terminator_sequence};
use crate::source::{ByteStep, read_byte};

#[must_use]
pub fn scan_line_continuation(bytes: &[u8], pos: usize) -> Option<usize> {
    match match_byte(bytes, pos, b'\\') {
        Some(start) => scan_line_terminator_sequence(bytes, start),
        None => None,
    }
}

pub enum LegacyEscapeKind {
    Octal,
    NonOctalDecimal,
}

pub struct LegacyEscape {
    pub kind: LegacyEscapeKind,
    pub next: usize,
}

fn plain_zero(bytes: &[u8], first: &ByteStep) -> bool {
    if first.value != b'0' {
        return false;
    }
    match read_byte(bytes, first.next) {
        Some(step) => !Radix::Decimal.accepts(step.value),
        None => true,
    }
}

fn octal_step(bytes: &[u8], pos: usize) -> usize {
    match read_byte(bytes, pos) {
        Some(step) if Radix::Octal.accepts(step.value) => step.next,
        Some(_) | None => pos,
    }
}

#[must_use]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub fn scan_legacy_escape(bytes: &[u8], pos: usize) -> Option<LegacyEscape> {
    let Some(start) = match_byte(bytes, pos, b'\\') else {
        return None;
    };
    let Some(first) = read_byte(bytes, start) else {
        return None;
    };
    if plain_zero(bytes, &first) {
        return None;
    }
    if Radix::Octal.accepts(first.value) {
        let second = octal_step(bytes, first.next);
        let next = if first.value <= b'3' && first.next < second {
            octal_step(bytes, second)
        } else {
            second
        };
        return Some(LegacyEscape {
            kind: LegacyEscapeKind::Octal,
            next,
        });
    }
    if Radix::Decimal.accepts(first.value) {
        return Some(LegacyEscape {
            kind: LegacyEscapeKind::NonOctalDecimal,
            next: first.next,
        });
    }
    None
}

#[cfg(test)]
mod tests {
    use super::LegacyEscapeKind::{NonOctalDecimal, Octal};
    use super::{LegacyEscape, scan_legacy_escape, scan_line_continuation};

    #[test]
    fn continuation_consumes_one_complete_line_terminator() {
        for (src, stop) in [
            ("\0\\\n", 3),
            ("\0\\\r\r", 3),
            ("\0\\\r\n\n", 4),
            ("\0\\\u{2028}x", 5),
            ("\0\\\u{2029}", 5),
        ] {
            assert_eq!(scan_line_continuation(src.as_bytes(), 1), Some(stop));
        }
        for src in ["", "\n", "\\", "\\n", "\\\0", "\\\u{85}"] {
            assert_eq!(scan_line_continuation(src.as_bytes(), 0), None);
        }
        assert_eq!(scan_line_continuation(b"\\\xe2\x80", 0), None);
        assert_eq!(scan_line_continuation(b"\\\n", usize::MAX), None);
    }

    #[test]
    fn legacy_escapes_require_a_decimal_digit_and_exclude_plain_zero() {
        for src in ["", "123", "\\", "\\\0", "\\x41", "\\0", "\\0a", "\\0\0"] {
            assert!(scan_legacy_escape(src.as_bytes(), 0).is_none());
        }
        assert!(scan_legacy_escape(b"\\1", usize::MAX).is_none());
        for digit in b'0'..=b'9' {
            let src = [0, b'\\', digit, b'7', b'7', b'7'];
            let escape = scan_legacy_escape(&src, 1).unwrap();
            assert!(matches!(
                (digit, escape.kind, escape.next),
                (b'0'..=b'3', Octal, 5)
                    | (b'4'..=b'7', Octal, 4)
                    | (b'8'..=b'9', NonOctalDecimal, 3)
            ));
        }
    }

    #[test]
    fn octal_escapes_stop_before_non_octal_digits() {
        for (src, stop) in [
            (r"\08", 2),
            (r"\09", 2),
            (r"\00", 3),
            (r"\001", 4),
            (r"\189", 2),
            (r"\328", 3),
            (r"\401", 3),
            (r"\7", 2),
            ("\\7\0", 2),
        ] {
            assert!(matches!(
                scan_legacy_escape(src.as_bytes(), 0),
                Some(LegacyEscape { kind: Octal, next }) if next == stop
            ));
        }
    }
}
