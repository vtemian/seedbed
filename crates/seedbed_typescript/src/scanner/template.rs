use super::escape::hex_digit;
use super::match_byte;
use super::run::match_pair;
use super::string::{DecodedUnit, Utf16Units, utf16};
use super::string_escape::{StringUnit, StringUnitKind, scan_escape_sequence, scan_legacy_escape};
use super::utf8::scan_source_character;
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

pub enum TemplateDelimiter {
    Backtick,
    Substitution,
}

pub enum TemplateStep {
    Finish {
        delimiter: TemplateDelimiter,
        stop: usize,
    },
    Unit(TemplateUnit),
}

fn raw_template_character(bytes: &[u8], pos: usize) -> Result<TemplateStep, LexError> {
    let Some(step) = scan_source_character(bytes, pos)? else {
        return Err(LexError::UnterminatedTemplate { offset: pos });
    };
    let (value, next) = if step.value == 13 {
        let next = match match_byte(bytes, step.next, b'\n') {
            Some(end) => end,
            None => step.next,
        };
        (10, next)
    } else {
        (step.value, step.next)
    };
    Ok(TemplateStep::Unit(TemplateUnit::Decoded(StringUnit {
        value: Some(value),
        next,
        kind: StringUnitKind::Raw,
    })))
}

pub fn scan_template_step(
    bytes: &[u8],
    pos: usize,
    tagged: bool,
) -> Result<TemplateStep, LexError> {
    if let Some(stop) = match_byte(bytes, pos, b'`') {
        return Ok(TemplateStep::Finish {
            delimiter: TemplateDelimiter::Backtick,
            stop,
        });
    }
    if let Some(stop) = match_pair(bytes, pos, b'$', b'{') {
        return Ok(TemplateStep::Finish {
            delimiter: TemplateDelimiter::Substitution,
            stop,
        });
    }
    match scan_template_escape(bytes, pos, tagged)? {
        Some(unit) => Ok(TemplateStep::Unit(unit)),
        None => raw_template_character(bytes, pos),
    }
}

pub enum TemplateValue {
    Decoded(DecodedUnit),
    Raw(Span),
}

#[must_use]
pub fn replay_template_unit(bytes: &[u8], pos: usize, stop: usize) -> Option<TemplateValue> {
    if pos >= stop {
        return None;
    }
    let Ok(TemplateStep::Unit(unit)) = scan_template_step(bytes, pos, true) else {
        return None;
    };
    match unit {
        TemplateUnit::Decoded(u) => {
            if u.next > stop {
                return None;
            }
            let units = match u.value {
                Some(value) => utf16(value),
                None => Utf16Units::Empty,
            };
            Some(TemplateValue::Decoded(DecodedUnit {
                units,
                next: u.next,
            }))
        }
        TemplateUnit::Invalid { span, .. } => {
            if span.stop > stop {
                return None;
            }
            Some(TemplateValue::Raw(span))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::TemplateDelimiter::{Backtick, Substitution};
    use super::TemplateStep::{Finish, Unit};
    use super::{
        TemplateUnit, TemplateValue, replay_template_unit, scan_template_escape, scan_template_step,
    };
    use crate::Utf16Units;
    use crate::Utf16Units::{Empty, Pair, Single};
    use crate::error::LexError;
    use crate::error::LexError::{
        HexDigitExpected, InvalidUtf8, LegacyOctalEscape, NonOctalDecimalEscape,
        UnexpectedEndOfText, UnicodeOutOfRange, UnterminatedTemplate, UnterminatedUnicodeEscape,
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

    #[test]
    fn delimiters_end_the_step_and_are_never_replayed_as_text() {
        for tagged in [false, true] {
            assert!(matches!(
                scan_template_step(b"x`y", 1, tagged),
                Ok(Finish {
                    delimiter: Backtick,
                    stop: 2
                })
            ));
            assert!(matches!(
                scan_template_step(b"x${y", 1, tagged),
                Ok(Finish {
                    delimiter: Substitution,
                    stop: 3
                })
            ));
            assert!(matches!(
                scan_template_step(b"x$", 1, tagged),
                Ok(Unit(TemplateUnit::Decoded(u))) if u.value == Some(36) && u.next == 2
            ));
        }
        assert!(replay_template_unit(b"x`y", 1, 3).is_none());
        assert!(replay_template_unit(b"x${y", 1, 4).is_none());
    }

    fn decoded(src: &str, next: usize) -> Utf16Units {
        let bytes = src.as_bytes();
        assert!(replay_template_unit(bytes, 1, next - 1).is_none());
        let Some(TemplateValue::Decoded(u)) = replay_template_unit(bytes, 1, src.len()) else {
            panic!("expected decoded template unit in {src:?}");
        };
        assert_eq!(u.next, next);
        u.units
    }

    #[test]
    fn replay_decodes_one_unit_without_splitting_line_endings_or_escapes() {
        assert!(matches!(decoded("x\ry", 2), Single(10)));
        assert!(matches!(decoded("x\r\ny", 3), Single(10)));
        assert!(matches!(decoded("x\\\r\ny", 4), Empty));
        assert!(matches!(decoded(r"x\${y", 3), Single(36)));
        assert!(matches!(decoded(r"x\`y", 3), Single(96)));
        assert!(matches!(decoded(r"x\uD800!", 7), Single(0xD800)));
        assert!(matches!(decoded(r"x\u{1F350}", 10), Pair(0xD83C, 0xDF50)));
        assert!(matches!(decoded("x🍐`", 5), Pair(0xD83C, 0xDF50)));
    }

    #[test]
    fn replay_preserves_the_invalid_spelling_before_a_substitution() {
        let bytes = br"x\x1${y";
        assert!(matches!(
            scan_template_step(bytes, 1, false),
            Err(HexDigitExpected { offset: 4 })
        ));
        assert!(matches!(
            scan_template_step(bytes, 1, true),
            Ok(Unit(TemplateUnit::Invalid {
                issue: HexDigitExpected { offset: 4 },
                ..
            }))
        ));
        assert!(replay_template_unit(bytes, 1, 3).is_none());
        assert!(matches!(replay_template_unit(bytes, 1, 4),
            Some(TemplateValue::Raw(s)) if (s.start, s.stop) == (1, 4)));
        assert!(replay_template_unit(bytes, 4, bytes.len()).is_none());
    }

    #[test]
    fn missing_text_and_malformed_bytes_cannot_be_replayed() {
        for tagged in [false, true] {
            assert!(matches!(
                scan_template_step(b"x", 1, tagged),
                Err(UnterminatedTemplate { offset: 1 })
            ));
            assert!(matches!(
                scan_template_step(b"x\xff", 1, tagged),
                Err(InvalidUtf8 { offset: 1 })
            ));
        }
        for bytes in [&b"x"[..], b"x\xff", b"x\\", b"x\\\xc2"] {
            assert!(replay_template_unit(bytes, 1, 3).is_none());
        }
    }
}
