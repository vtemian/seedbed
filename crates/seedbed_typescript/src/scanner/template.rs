use super::escape::hex_digit;
use super::match_byte;
use super::run::match_pair;
use super::string_escape::{StringUnit, scan_escape_sequence, scan_legacy_escape};
use crate::error::LexError;
use crate::source::read_byte;
use crate::text::Span;

pub enum TemplateUnit {
    Decoded(StringUnit),
    Invalid { span: Span, issue: LexError },
}

fn template_hex_end(bytes: &[u8], mut pos: usize) -> usize {
    loop {
        let Some(step) = read_byte(bytes, pos) else {
            return pos;
        };
        if hex_digit(step.value).is_none() {
            return pos;
        }
        pos = step.next;
    }
}

fn template_braced_end(bytes: &[u8], first: usize) -> usize {
    let last = template_hex_end(bytes, first);
    match match_byte(bytes, last, b'}') {
        Some(next) => next,
        None => last,
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn invalid_template_end(bytes: &[u8], pos: usize) -> Option<usize> {
    if let Some(legacy) = scan_legacy_escape(bytes, pos) {
        return Some(legacy.next);
    }
    if let Some(start) = match_pair(bytes, pos, b'\\', b'x') {
        return Some(template_hex_end(bytes, start));
    }
    let Some(start) = match_pair(bytes, pos, b'\\', b'u') else {
        return None;
    };
    match match_byte(bytes, start, b'{') {
        Some(first) => Some(template_braced_end(bytes, first)),
        None => Some(template_hex_end(bytes, start)),
    }
}

pub fn scan_template_escape(
    bytes: &[u8],
    pos: usize,
    tagged: bool,
) -> Result<Option<TemplateUnit>, LexError> {
    match scan_escape_sequence(bytes, pos) {
        Ok(Some(unit)) => Ok(Some(TemplateUnit::Decoded(unit))),
        Ok(None) => Ok(None),
        Err(issue) => {
            if !tagged {
                return Err(issue);
            }
            let Some(stop) = invalid_template_end(bytes, pos) else {
                return Err(issue);
            };
            Ok(Some(TemplateUnit::Invalid {
                span: Span { start: pos, stop },
                issue,
            }))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{TemplateUnit, scan_template_escape};
    use crate::error::LexError;
    use crate::error::LexError::{
        HexDigitExpected, InvalidUtf8, LegacyOctalEscape, NonOctalDecimalEscape,
        UnexpectedEndOfText, UnicodeOutOfRange, UnterminatedUnicodeEscape,
    };

    fn issue(src: &str, stop: usize, tagged: bool) -> LexError {
        match (tagged, scan_template_escape(src.as_bytes(), 1, tagged)) {
            (false, Err(error)) => error,
            (true, Ok(Some(TemplateUnit::Invalid { span, issue }))) => {
                assert_eq!((span.start, span.stop), (1, stop), "{src}");
                issue
            }
            _ => panic!("expected invalid escape in {src}"),
        }
    }

    #[test]
    fn tagged_recovery_preserves_the_strict_issue_and_next_delimiter() {
        for tagged in [false, true] {
            for (src, stop) in [(r"a\08", 3), (r"a\3777", 5), (r"a\777", 4)] {
                assert!(matches!(
                    issue(src, stop, tagged),
                    LegacyOctalEscape { offset: 1 }
                ));
            }
            assert!(matches!(
                issue(r"a\8", 3, tagged),
                NonOctalDecimalEscape { offset: 1 }
            ));
            for (src, stop) in [(r"a\x1`", 4), (r"a\u1\8", 4), (r"a\u{}", 5)] {
                assert!(matches!(
                    issue(src, stop, tagged),
                    HexDigitExpected { offset: 4 }
                ));
            }
            assert!(matches!(
                issue(r"a\u{12", 6, tagged),
                UnexpectedEndOfText { offset: 6 }
            ));
            assert!(matches!(
                issue(r"a\u{1${", 5, tagged),
                UnterminatedUnicodeEscape { offset: 5 }
            ));
            assert!(matches!(
                issue(r"a\u{110000abcd}", 15, tagged),
                UnicodeOutOfRange { offset: 4 }
            ));
        }
    }

    #[test]
    fn tagging_preserves_decoded_units_misses_and_hard_errors() {
        for tagged in [false, true] {
            assert!(matches!(scan_template_escape(b"a$", 1, tagged), Ok(None)));
            assert!(matches!(
                scan_template_escape(b"", usize::MAX, tagged),
                Ok(None)
            ));
            assert!(matches!(
                scan_template_escape(b"a\\", 1, tagged),
                Err(UnexpectedEndOfText { offset: 2 })
            ));
            assert!(matches!(
                scan_template_escape(b"a\\\xff", 1, tagged),
                Err(InvalidUtf8 { offset: 2 })
            ));
            for (src, value, stop) in [
                (r"a\0", Some(0), 3),
                (r"a\$", Some(36), 3),
                (r"a\x410", Some(65), 5),
                (r"a\uD800", Some(0xD800), 7),
                (r"a\u{1F350}", Some(0x1_F350), 10),
                ("a\\\r\n", None, 4),
            ] {
                assert!(matches!(scan_template_escape(src.as_bytes(), 1, tagged),
                    Ok(Some(TemplateUnit::Decoded(u))) if (u.value, u.next) == (value, stop)));
            }
        }
    }
}
