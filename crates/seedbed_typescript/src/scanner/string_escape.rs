use super::digits::Radix;
use super::escape::hex_digits;
use super::run::match_pair;
use super::utf8::scan_source_character;
use super::{match_byte, scan_line_terminator_sequence};
use crate::error::LexError;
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

pub enum StringUnitKind {
    Raw,
    Simple,
    Identity,
    Hex,
    Fixed,
    Braced,
    Continuation,
}

pub struct StringUnit {
    pub value: Option<u32>,
    pub next: usize,
    pub kind: StringUnitKind,
}

type UnitResult = Result<Option<StringUnit>, LexError>;

fn fixed_hex(bytes: &[u8], start: usize, width: usize, kind: StringUnitKind) -> UnitResult {
    let Some(run) = hex_digits(bytes, start, width) else {
        return Err(LexError::UnicodeOutOfRange { offset: start });
    };
    if run.next - start != width {
        return Err(LexError::HexDigitExpected { offset: run.next });
    }
    Ok(Some(StringUnit {
        value: Some(run.value),
        next: run.next,
        kind,
    }))
}

pub fn scan_hex_escape(bytes: &[u8], pos: usize) -> UnitResult {
    let Some(start) = match_pair(bytes, pos, b'\\', b'x') else {
        return Ok(None);
    };
    fixed_hex(bytes, start, 2, StringUnitKind::Hex)
}

fn braced_hex(bytes: &[u8], first: usize) -> UnitResult {
    let Some(run) = hex_digits(bytes, first, bytes.len()) else {
        return Err(LexError::UnicodeOutOfRange { offset: first });
    };
    if first >= run.next {
        return Err(LexError::HexDigitExpected { offset: run.next });
    }
    let Some(next) = match_byte(bytes, run.next, b'}') else {
        if run.next == bytes.len() {
            return Err(LexError::UnexpectedEndOfText { offset: run.next });
        }
        return Err(LexError::UnterminatedUnicodeEscape { offset: run.next });
    };
    Ok(Some(StringUnit {
        value: Some(run.value),
        next,
        kind: StringUnitKind::Braced,
    }))
}

fn string_unicode_escape(bytes: &[u8], pos: usize) -> UnitResult {
    let Some(start) = match_pair(bytes, pos, b'\\', b'u') else {
        return Ok(None);
    };
    match match_byte(bytes, start, b'{') {
        Some(first) => braced_hex(bytes, first),
        None => fixed_hex(bytes, start, 4, StringUnitKind::Fixed),
    }
}

fn simple_escape(value: u32) -> Option<u32> {
    match value {
        34 | 39 | 92 => Some(value),
        48 => Some(0),
        98 => Some(8),
        102 => Some(12),
        110 => Some(10),
        114 => Some(13),
        116 => Some(9),
        118 => Some(11),
        _ => None,
    }
}

fn escaped_character(bytes: &[u8], start: usize) -> UnitResult {
    let Some(step) = scan_source_character(bytes, start)? else {
        return Err(LexError::UnexpectedEndOfText { offset: start });
    };
    let (value, kind) = match simple_escape(step.value) {
        Some(code) => (code, StringUnitKind::Simple),
        None => (step.value, StringUnitKind::Identity),
    };
    Ok(Some(StringUnit {
        value: Some(value),
        next: step.next,
        kind,
    }))
}

pub fn scan_escape_sequence(bytes: &[u8], pos: usize) -> UnitResult {
    let Some(start) = match_byte(bytes, pos, b'\\') else {
        return Ok(None);
    };
    if let Some(next) = scan_line_continuation(bytes, pos) {
        return Ok(Some(StringUnit {
            value: None,
            next,
            kind: StringUnitKind::Continuation,
        }));
    }
    if let Some(legacy) = scan_legacy_escape(bytes, pos) {
        return Err(match legacy.kind {
            LegacyEscapeKind::Octal => LexError::LegacyOctalEscape { offset: pos },
            LegacyEscapeKind::NonOctalDecimal => LexError::NonOctalDecimalEscape { offset: pos },
        });
    }
    if let Some(unit) = scan_hex_escape(bytes, pos)? {
        return Ok(Some(unit));
    }
    if let Some(unit) = string_unicode_escape(bytes, pos)? {
        return Ok(Some(unit));
    }
    escaped_character(bytes, start)
}

#[cfg(test)]
mod tests {
    use super::LegacyEscapeKind::{NonOctalDecimal, Octal};
    use super::StringUnitKind::{Braced, Continuation, Fixed, Hex, Identity, Simple};
    use super::{
        LegacyEscape, StringUnit, StringUnitKind, UnitResult, scan_escape_sequence,
        scan_hex_escape, scan_legacy_escape, scan_line_continuation,
    };
    use crate::error::LexError::{
        HexDigitExpected, InvalidUtf8, LegacyOctalEscape, NonOctalDecimalEscape,
        UnexpectedEndOfText, UnicodeOutOfRange, UnterminatedUnicodeEscape,
    };

    #[test]
    fn hex_escapes_require_exactly_two_digits_after_lowercase_x() {
        for (src, code) in [(r"ab\x00", 0), (r"ab\xFf0", 255)] {
            assert!(matches!(
                scan_hex_escape(src.as_bytes(), 2),
                Ok(Some(StringUnit { value: Some(v), next: 6, kind: Hex })) if v == code
            ));
        }
        for src in [r"\", r"\X41", r"\u0061", "x41"] {
            assert!(matches!(scan_hex_escape(src.as_bytes(), 0), Ok(None)));
        }
        for (src, at) in [(r"a\x", 3), (r"a\xg0", 3), (r"a\xF", 4), (r"a\x1_2", 4)] {
            assert!(matches!(
                scan_hex_escape(src.as_bytes(), 1),
                Err(HexDigitExpected { offset }) if offset == at
            ));
        }
        assert!(matches!(scan_hex_escape(br"\x00", usize::MAX), Ok(None)));
    }

    fn read(src: &str) -> UnitResult {
        scan_escape_sequence(src.as_bytes(), 1)
    }

    fn unit(src: &str) -> (StringUnitKind, Option<u32>, usize) {
        let Ok(Some(u)) = read(src) else {
            panic!("expected an escape in {src:?}");
        };
        (u.kind, u.value, u.next)
    }

    #[test]
    fn escape_sequences_preserve_form_value_and_byte_end() {
        assert!(matches!(unit(r"a\0"), (Simple, Some(0), 3)));
        assert!(matches!(unit(r"a\n"), (Simple, Some(10), 3)));
        assert!(matches!(unit("a\\\0"), (Identity, Some(0), 3)));
        assert!(matches!(unit(r"a\🍐!"), (Identity, Some(0x1_F350), 6)));
        assert!(matches!(unit(r"a\x410"), (Hex, Some(65), 5)));
        assert!(matches!(unit(r"a\uD8000"), (Fixed, Some(0xD800), 7)));
        assert!(matches!(unit(r"a\u{dfff}"), (Braced, Some(0xDFFF), 9)));
        assert!(matches!(
            unit(r"a\u{00010400}"),
            (Braced, Some(0x1_0400), 13)
        ));
        assert!(matches!(unit("a\\\r\n\n"), (Continuation, None, 4)));
        assert!(matches!(unit("a\\\u{2028}"), (Continuation, None, 5)));
        for pos in [0, 1, usize::MAX] {
            assert!(matches!(scan_escape_sequence(b"a", pos), Ok(None)));
        }
    }

    #[test]
    fn escape_errors_report_the_first_failure_after_a_backslash() {
        assert!(matches!(
            read(r"a\"),
            Err(UnexpectedEndOfText { offset: 2 })
        ));
        for src in [r"a\08", r"a\377"] {
            assert!(matches!(read(src), Err(LegacyOctalEscape { offset: 1 })));
        }
        for src in [r"a\8", r"a\9"] {
            assert!(matches!(
                read(src),
                Err(NonOctalDecimalEscape { offset: 1 })
            ));
        }
        for src in [r"a\x1", r"a\u0!", r"a\u{", r"a\u{}"] {
            assert!(matches!(read(src), Err(HexDigitExpected { offset: 4 })));
        }
        assert!(matches!(
            read(r"a\u{41"),
            Err(UnexpectedEndOfText { offset: 6 })
        ));
        assert!(matches!(
            read(r"a\u{41z"),
            Err(UnterminatedUnicodeEscape { offset: 6 })
        ));
        for src in [r"a\u{110000}", r"a\u{110000", r"a\u{00110000!"] {
            assert!(matches!(read(src), Err(UnicodeOutOfRange { offset: 4 })));
        }
        assert!(matches!(
            scan_escape_sequence(b"a\\\xed\xa0\x80", 1),
            Err(InvalidUtf8 { offset: 2 })
        ));
    }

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
