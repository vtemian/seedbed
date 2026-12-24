use super::escape::hex_digit;
use super::match_byte;
use super::run::match_pair;
use super::string::{self, DecodedUnit, StringFlags, Utf16Units, utf16};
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

pub struct TemplateFlags {
    pub escapes: StringFlags,
    pub issue: Option<LexError>,
}

pub struct TemplateLiteral {
    pub span: Span,
    pub continuation: bool,
    pub delimiter: TemplateDelimiter,
    pub flags: TemplateFlags,
}

fn advance(flags: TemplateFlags, unit: TemplateUnit) -> (usize, TemplateFlags) {
    match unit {
        TemplateUnit::Decoded(u) => (
            u.next,
            TemplateFlags {
                escapes: string::add(&flags.escapes, &u),
                issue: flags.issue,
            },
        ),
        TemplateUnit::Invalid { span, issue } => {
            let first = if flags.issue.is_some() {
                flags.issue
            } else {
                Some(issue)
            };
            (
                span.stop,
                TemplateFlags {
                    escapes: flags.escapes,
                    issue: first,
                },
            )
        }
    }
}

fn template_run(
    bytes: &[u8],
    mut pos: usize,
    permissive: bool,
) -> Result<(TemplateDelimiter, usize, TemplateFlags), LexError> {
    let mut flags = TemplateFlags {
        escapes: StringFlags {
            fixed: false,
            braced: false,
            hex: false,
        },
        issue: None,
    };
    loop {
        match scan_template_step(bytes, pos, permissive)? {
            TemplateStep::Finish { delimiter, stop } => return Ok((delimiter, stop, flags)),
            TemplateStep::Unit(unit) => (pos, flags) = advance(flags, unit),
        }
    }
}

type LiteralResult = Result<Option<TemplateLiteral>, LexError>;

pub fn scan_template_literal(
    bytes: &[u8],
    start: usize,
    continuation: bool,
    tagged: bool,
) -> LiteralResult {
    let open = if continuation { b'}' } else { b'`' };
    let Some(pos) = match_byte(bytes, start, open) else {
        return Ok(None);
    };
    let (delimiter, stop, flags) = template_run(bytes, pos, !continuation || tagged)?;
    if !tagged && let Some(issue) = flags.issue {
        return Err(issue);
    }
    Ok(Some(TemplateLiteral {
        span: Span { start, stop },
        continuation,
        delimiter,
        flags,
    }))
}

fn template_piece(
    bytes: &[u8],
    pos: usize,
    continuation: bool,
    tagged: bool,
    delimiter: TemplateDelimiter,
) -> LiteralResult {
    let Some(literal) = scan_template_literal(bytes, pos, continuation, tagged)? else {
        return Ok(None);
    };
    match (&literal.delimiter, delimiter) {
        (TemplateDelimiter::Backtick, TemplateDelimiter::Backtick)
        | (TemplateDelimiter::Substitution, TemplateDelimiter::Substitution) => Ok(Some(literal)),
        (TemplateDelimiter::Substitution, TemplateDelimiter::Backtick)
        | (TemplateDelimiter::Backtick, TemplateDelimiter::Substitution) => Ok(None),
    }
}

pub fn scan_no_substitution_template(bytes: &[u8], pos: usize, tagged: bool) -> LiteralResult {
    template_piece(bytes, pos, false, tagged, TemplateDelimiter::Backtick)
}

pub fn scan_template_head(bytes: &[u8], pos: usize, tagged: bool) -> LiteralResult {
    template_piece(bytes, pos, false, tagged, TemplateDelimiter::Substitution)
}

pub fn scan_template_middle(bytes: &[u8], pos: usize, tagged: bool) -> LiteralResult {
    template_piece(bytes, pos, true, tagged, TemplateDelimiter::Substitution)
}

pub fn scan_template_tail(bytes: &[u8], pos: usize, tagged: bool) -> LiteralResult {
    template_piece(bytes, pos, true, tagged, TemplateDelimiter::Backtick)
}

#[cfg(test)]
mod tests {
    use super::TemplateDelimiter::{Backtick, Substitution};
    use super::TemplateStep::{Finish, Unit};
    use super::{
        TemplateUnit, TemplateValue, replay_template_unit, scan_no_substitution_template,
        scan_template_escape, scan_template_head, scan_template_literal, scan_template_middle,
        scan_template_step, scan_template_tail,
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

    #[test]
    fn exactly_one_reader_matches_each_pair_of_delimiters() {
        for (src, selected, stop) in [
            ("x``;", 0, 3),
            (r"x`\`\${x}`!", 0, 10),
            ("x`🍐${y}", 1, 8),
            ("x}${y}", 2, 4),
            (r"x}a\`b`;", 3, 7),
            ("x}`;", 3, 3),
        ] {
            check_readers(src, selected, stop);
        }
    }

    fn check_readers(src: &str, selected: usize, stop: usize) {
        let readers = [
            scan_no_substitution_template,
            scan_template_head,
            scan_template_middle,
            scan_template_tail,
        ];
        for (i, read) in readers.iter().enumerate() {
            let result = read(src.as_bytes(), 1, false);
            if i != selected {
                assert!(matches!(result, Ok(None)), "{src}");
                continue;
            }
            let Ok(Some(t)) = result else {
                panic!("expected template fragment in {src}");
            };
            assert_eq!((t.span.start, t.span.stop), (1, stop));
            assert_eq!(t.continuation, i >= 2);
            assert_eq!(matches!(t.delimiter, Backtick), matches!(i, 0 | 3));
            assert!(t.flags.issue.is_none());
        }
    }

    #[test]
    fn tagged_fragments_keep_the_first_issue_and_all_valid_escape_flags() {
        let bytes = br"x}\x41\8\u0042\u{}\u{43}${x}";
        let Ok(Some(t)) = scan_template_middle(bytes, 1, true) else {
            panic!("expected tagged middle");
        };
        assert_eq!(t.span.stop, bytes.len() - 2);
        let flags = t.flags.escapes;
        assert!(flags.fixed && flags.braced && flags.hex);
        assert!(matches!(
            t.flags.issue,
            Some(NonOctalDecimalEscape { offset: 6 })
        ));
        assert!(matches!(
            scan_template_middle(bytes, 1, false),
            Err(NonOctalDecimalEscape { offset: 6 })
        ));
    }

    #[test]
    fn initial_scan_defers_invalid_escapes_but_strict_continuations_fail_immediately() {
        assert!(matches!(
            scan_template_head(br"`\8${", 0, false),
            Err(NonOctalDecimalEscape { offset: 1 })
        ));
        assert!(matches!(
            scan_no_substitution_template(br"`\8", 0, false),
            Err(UnterminatedTemplate { offset: 3 })
        ));
        assert!(matches!(
            scan_template_tail(br"}\8", 0, false),
            Err(NonOctalDecimalEscape { offset: 1 })
        ));
        assert!(matches!(
            scan_template_tail(br"}\8", 0, true),
            Err(UnterminatedTemplate { offset: 3 })
        ));
        for tagged in [false, true] {
            assert!(matches!(
                scan_template_literal(b"`\\8\xff", 0, false, tagged),
                Err(InvalidUtf8 { offset: 3 })
            ));
            assert!(matches!(
                scan_template_literal(b"}\\", 0, true, tagged),
                Err(UnexpectedEndOfText { offset: 2 })
            ));
            assert!(matches!(
                scan_template_literal(b"", usize::MAX, false, tagged),
                Ok(None)
            ));
        }
    }
}
