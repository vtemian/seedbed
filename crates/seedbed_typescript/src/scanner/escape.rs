use super::match_byte;
use super::run::match_pair;
use crate::source::read_byte;

#[derive(Clone, Copy)]
pub enum EscapeForm {
    Fixed,
    Braced,
}

pub struct UnicodeEscape {
    pub value: u32,
    pub next: usize,
    pub form: EscapeForm,
}

pub(super) struct HexRun {
    pub(super) value: u32,
    pub(super) next: usize,
}

pub(super) fn hex_digit(byte: u8) -> Option<u32> {
    let b = u32::from(byte);
    match byte {
        b'0'..=b'9' => Some(b - 48),
        b'A'..=b'F' => Some(b - 55),
        b'a'..=b'f' => Some(b - 87),
        _ => None,
    }
}

pub(super) fn hex_digits(bytes: &[u8], mut pos: usize, mut limit: usize) -> Option<HexRun> {
    let mut value = 0;
    while limit > 0 {
        let Some(step) = read_byte(bytes, pos) else {
            break;
        };
        let Some(digit) = hex_digit(step.value) else {
            break;
        };
        value = value * 16 + digit;
        if value > 0x10_FFFF {
            return None;
        }
        pos = step.next;
        limit -= 1;
    }
    Some(HexRun { value, next: pos })
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub(super) fn escape_head(bytes: &[u8], pos: usize) -> Option<(EscapeForm, HexRun)> {
    let Some(start) = match_pair(bytes, pos, b'\\', b'u') else {
        return None;
    };
    if let Some(first) = match_byte(bytes, start, b'{') {
        let Some(digits) = hex_digits(bytes, first, bytes.len()) else {
            return None;
        };
        if first < digits.next {
            return Some((EscapeForm::Braced, digits));
        }
    } else {
        let Some(digits) = hex_digits(bytes, start, 4) else {
            return None;
        };
        if digits.next - start == 4 {
            return Some((EscapeForm::Fixed, digits));
        }
    }
    None
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub(super) fn finish_escape(
    bytes: &[u8],
    form: EscapeForm,
    digits: &HexRun,
) -> Option<UnicodeEscape> {
    let next = match form {
        EscapeForm::Fixed => digits.next,
        EscapeForm::Braced => match match_byte(bytes, digits.next, b'}') {
            Some(stop) => stop,
            None => return None,
        },
    };
    Some(UnicodeEscape {
        value: digits.value,
        next,
        form,
    })
}

#[must_use]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub fn scan_unicode_escape(bytes: &[u8], pos: usize) -> Option<UnicodeEscape> {
    let Some((form, digits)) = escape_head(bytes, pos) else {
        return None;
    };
    finish_escape(bytes, form, &digits)
}

#[cfg(test)]
mod tests {
    use super::{EscapeForm, UnicodeEscape, escape_head, hex_digit, scan_unicode_escape};
    use alloc::vec;

    #[test]
    fn hex_digits_match_ascii_only() {
        for b in 0..=u8::MAX {
            assert_eq!(hex_digit(b), char::from(b).to_digit(16));
        }
    }

    #[test]
    fn fixed_reads_exactly_four_digits_including_code_units() {
        for (src, code) in [
            (br"x\u00610", 97),
            (br"x\u0000;", 0),
            (br"x\uD800!", 0xD800),
            (br"x\uFffF0", 0xFFFF),
        ] {
            assert!(matches!(
                scan_unicode_escape(src, 1),
                Some(UnicodeEscape { value, next: 7, form: EscapeForm::Fixed }) if value == code
            ));
        }
    }

    #[test]
    fn braced_consumes_the_closer_and_allows_leading_zeros() {
        for (src, code) in [
            (r"\u{0}", 0),
            (r"\u{dFFF}", 0xDFFF),
            (r"\u{00010400}", 0x1_0400),
            (r"\u{10FFff}", 0x10_FFFF),
        ] {
            assert!(matches!(
                scan_unicode_escape(src.as_bytes(), 0),
                Some(UnicodeEscape { value, next, form: EscapeForm::Braced })
                    if value == code && next == src.len()
            ));
        }
        let mut src = vec![b'0'; 100_000];
        src[..3].copy_from_slice(br"\u{");
        src.extend_from_slice(b"61}0");
        assert!(matches!(
            scan_unicode_escape(&src, 0),
            Some(UnicodeEscape {
                value: 97,
                next: 100_003,
                form: EscapeForm::Braced
            })
        ));
    }

    #[test]
    fn malformed_and_incomplete_escapes_do_not_consume_a_character() {
        for src in [
            "",
            r"\",
            r"\U1234",
            r"\x61",
            r"\u12",
            r"\u01_0",
            r"\u{",
            r"\u{}",
            r"\u{110000}",
            r"\u{FFFFFFFFFFFFFFFF}",
            r"\u{1_2}",
            r"\u{61",
            r"\u{61x",
        ] {
            assert!(scan_unicode_escape(src.as_bytes(), 0).is_none());
        }
        for src in [r"\u{61", r"\u{61x"] {
            assert!(matches!(
                escape_head(src.as_bytes(), 0),
                Some((EscapeForm::Braced, digits)) if digits.value == 97 && digits.next == 5
            ));
        }
        assert!(scan_unicode_escape(br"\u0061", 6).is_none());
        assert!(scan_unicode_escape(br"\u0061", usize::MAX).is_none());
    }
}
