use super::match_byte;
use super::string_escape::{StringUnit, StringUnitKind, scan_escape_sequence};
use super::utf8::scan_source_character;
use crate::error::LexError;
use crate::text::Span;

#[derive(Clone, Copy)]
pub enum StringQuote {
    Single,
    Double,
}

impl StringQuote {
    pub(super) fn byte(self) -> u8 {
        match self {
            Self::Single => b'\'',
            Self::Double => b'"',
        }
    }
}

fn raw_string_character(bytes: &[u8], pos: usize) -> Result<Option<StringUnit>, LexError> {
    let Some(step) = scan_source_character(bytes, pos)? else {
        return Err(LexError::UnterminatedString { offset: pos });
    };
    if matches!(step.value, 10 | 13) {
        return Err(LexError::UnterminatedString { offset: pos });
    }
    Ok(Some(StringUnit {
        value: Some(step.value),
        next: step.next,
        kind: StringUnitKind::Raw,
    }))
}

pub fn scan_string_character(
    bytes: &[u8],
    pos: usize,
    quote: StringQuote,
) -> Result<Option<StringUnit>, LexError> {
    if match_byte(bytes, pos, quote.byte()).is_some() {
        return Ok(None);
    }
    match scan_escape_sequence(bytes, pos)? {
        Some(unit) => Ok(Some(unit)),
        None => raw_string_character(bytes, pos),
    }
}

pub struct StringFlags {
    pub fixed: bool,
    pub braced: bool,
    pub hex: bool,
}

pub struct StringLiteral {
    pub span: Span,
    pub quote: StringQuote,
    pub flags: StringFlags,
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub(super) fn string_start(bytes: &[u8], pos: usize) -> Option<(StringQuote, usize)> {
    if let Some(first) = match_byte(bytes, pos, b'\'') {
        return Some((StringQuote::Single, first));
    }
    let Some(first) = match_byte(bytes, pos, b'"') else {
        return None;
    };
    Some((StringQuote::Double, first))
}

pub(super) fn add(flags: &StringFlags, unit: &StringUnit) -> StringFlags {
    StringFlags {
        fixed: flags.fixed || matches!(unit.kind, StringUnitKind::Fixed),
        braced: flags.braced || matches!(unit.kind, StringUnitKind::Braced),
        hex: flags.hex || matches!(unit.kind, StringUnitKind::Hex),
    }
}

pub fn scan_string_literal(bytes: &[u8], start: usize) -> Result<Option<StringLiteral>, LexError> {
    let Some((quote, mut pos)) = string_start(bytes, start) else {
        return Ok(None);
    };
    let mut flags = StringFlags {
        fixed: false,
        braced: false,
        hex: false,
    };
    loop {
        let Some(unit) = scan_string_character(bytes, pos, quote)? else {
            return Ok(Some(StringLiteral {
                span: Span {
                    start,
                    stop: pos + 1,
                },
                quote,
                flags,
            }));
        };
        flags = add(&flags, &unit);
        pos = unit.next;
    }
}

pub enum Utf16Units {
    Empty,
    Single(u32),
    Pair(u32, u32),
}

pub struct DecodedUnit {
    pub units: Utf16Units,
    pub next: usize,
}

pub(crate) fn utf16(value: u32) -> Utf16Units {
    if value < 0x1_0000 {
        return Utf16Units::Single(value);
    }
    let offset = value - 0x1_0000;
    Utf16Units::Pair(0xD800 + offset / 1024, 0xDC00 + offset % 1024)
}

#[must_use]
pub fn replay_string_unit(
    bytes: &[u8],
    pos: usize,
    stop: usize,
    quote: StringQuote,
) -> Option<DecodedUnit> {
    if pos >= stop {
        return None;
    }
    let Ok(Some(unit)) = scan_string_character(bytes, pos, quote) else {
        return None;
    };
    if unit.next > stop {
        return None;
    }
    let units = match unit.value {
        Some(value) => utf16(value),
        None => Utf16Units::Empty,
    };
    Some(DecodedUnit {
        units,
        next: unit.next,
    })
}

#[cfg(test)]
mod tests {
    use super::StringQuote::{Double, Single};
    use super::StringUnitKind::{Braced, Continuation, Fixed, Raw, Simple};
    use super::Utf16Units::{Empty, Pair, Single as Unit};
    use super::{
        StringQuote, StringUnitKind, Utf16Units, replay_string_unit, scan_string_character,
        scan_string_literal, utf16,
    };
    use crate::error::LexError::{
        HexDigitExpected, InvalidPosition, InvalidUtf8, LegacyOctalEscape, UnexpectedEndOfText,
        UnterminatedString,
    };

    #[test]
    fn literals_include_both_quotes_and_accumulate_escape_flags() {
        for (src, expected) in [
            ("x'';", (false, false, false)),
            ("x\"\0🍐'\\\"\\\r\n\";", (false, false, false)),
            (r"x'\uD800';", (true, false, false)),
            (r#"x"\u{1F350}";"#, (false, true, false)),
            (r"x'\x41\n\q';", (false, false, true)),
            (r"x'\u0061b\u{63}\x64e';", (true, true, true)),
        ] {
            let Ok(Some(literal)) = scan_string_literal(src.as_bytes(), 1) else {
                panic!("expected a string literal in {src:?}");
            };
            assert_eq!(literal.quote.byte(), src.as_bytes()[1]);
            assert_eq!((literal.span.start, literal.span.stop), (1, src.len() - 1));
            let flags = literal.flags;
            assert_eq!((flags.fixed, flags.braced, flags.hex), expected);
        }
    }

    #[test]
    fn literals_only_inspect_bytes_from_opening_to_closing_quote() {
        let src = b" `\xff''\xff";
        for pos in [0, 1, 2, src.len(), usize::MAX] {
            assert!(matches!(scan_string_literal(src, pos), Ok(None)));
        }
        assert!(matches!(
            scan_string_literal(src, 3),
            Ok(Some(s)) if s.span.start == 3 && s.span.stop == 5
        ));
    }

    #[test]
    fn literals_report_the_first_failure_at_its_byte_offset() {
        for (src, end) in [("x'a\"", 4), ("x'a\r\n'", 3), ("x'a\n\\x'", 3)] {
            assert!(matches!(
                scan_string_literal(src.as_bytes(), 1),
                Err(UnterminatedString { offset }) if offset == end
            ));
        }
        assert!(matches!(
            scan_string_literal(b"x'\xed\xa0\x80\\8'", 1),
            Err(InvalidUtf8 { offset: 2 })
        ));
        assert!(matches!(
            scan_string_literal(br"x'\08\9'", 1),
            Err(LegacyOctalEscape { offset: 2 })
        ));
        assert!(matches!(
            scan_string_literal(br"x'\x0\8'", 1),
            Err(HexDigitExpected { offset: 5 })
        ));
        assert!(matches!(
            scan_string_literal(b"x'\\", 1),
            Err(UnexpectedEndOfText { offset: 3 })
        ));
    }

    fn read(src: &str, quote: StringQuote) -> (StringUnitKind, Option<u32>, usize) {
        let Ok(Some(unit)) = scan_string_character(src.as_bytes(), 1, quote) else {
            panic!("expected a string character in {src:?}");
        };
        (unit.kind, unit.value, unit.next)
    }

    #[test]
    fn only_the_matching_unescaped_quote_ends_a_string() {
        for (src, quote) in [(b"x'", Single), (b"x\"", Double)] {
            assert!(matches!(scan_string_character(src, 1, quote), Ok(None)));
            assert!(replay_string_unit(src, 1, 2, quote).is_none());
        }
        assert!(matches!(read("x'", Double), (Raw, Some(39), 2)));
        assert!(matches!(read("x\"", Single), (Raw, Some(34), 2)));
        assert!(matches!(read("x\\'", Single), (Simple, Some(39), 3)));
        assert!(matches!(read("x\\\"", Double), (Simple, Some(34), 3)));
    }

    #[test]
    fn characters_keep_escape_form_and_exclusive_byte_end() {
        assert!(matches!(read("x\0", Single), (Raw, Some(0), 2)));
        assert!(matches!(read(r"x\0", Single), (Simple, Some(0), 3)));
        assert!(matches!(read("x\\\r\n", Double), (Continuation, None, 4)));
        assert!(matches!(read("x\u{2028}", Single), (Raw, Some(0x2028), 4)));
        assert!(matches!(read("x🍐", Single), (Raw, Some(0x1_F350), 5)));
        assert!(matches!(read(r"x\uD800", Single), (Fixed, Some(0xD800), 7)));
        assert!(matches!(
            read(r"x\u{dfff}", Single),
            (Braced, Some(0xDFFF), 9)
        ));
    }

    fn replay(src: &str) -> (Utf16Units, usize) {
        let unit = replay_string_unit(src.as_bytes(), 1, src.len(), Double).unwrap();
        (unit.units, unit.next)
    }

    #[test]
    fn utf16_preserves_every_scalar_and_isolated_surrogate() {
        let mut buffer = [0; 2];
        for value in 0..=0x10_FFFF {
            let Some(ch) = char::from_u32(value) else {
                assert!(matches!(utf16(value), Unit(u) if u == value));
                continue;
            };
            match (ch.encode_utf16(&mut buffer), utf16(value)) {
                ([a], Unit(u)) => assert_eq!(u, u32::from(*a)),
                ([a, b], Pair(u, v)) => assert_eq!((u, v), (u32::from(*a), u32::from(*b))),
                _ => panic!("wrong UTF-16 width for {value}"),
            }
        }
    }

    #[test]
    fn replay_preserves_utf16_units_without_crossing_the_limit() {
        assert!(matches!(replay("x\\\r\n"), (Empty, 4)));
        assert!(matches!(replay(r"x\0"), (Unit(0), 3)));
        assert!(matches!(replay(r"x\uD800"), (Unit(0xD800), 7)));
        assert!(matches!(replay("x🍐!"), (Pair(0xD83C, 0xDF50), 5)));
        assert!(matches!(replay(r"x\u{10ffff}"), (Pair(0xDBFF, 0xDFFF), 11)));
        for src in ["x🍐", "x\\\r\n", r"x\uD800", r"x\u{10ffff}"] {
            for stop in 0..src.len() {
                assert!(replay_string_unit(src.as_bytes(), 1, stop, Double).is_none());
            }
        }
    }

    #[test]
    fn character_failures_keep_their_offsets_and_do_not_replay() {
        for src in ["x", "x\r", "x\n"] {
            assert!(matches!(
                scan_string_character(src.as_bytes(), 1, Single),
                Err(UnterminatedString { offset: 1 })
            ));
            assert!(replay_string_unit(src.as_bytes(), 1, 2, Single).is_none());
        }
        for src in [b"x\x80".as_slice(), b"x\xed\xa0\x80", b"x\xf0\x9f"] {
            assert!(matches!(
                scan_string_character(src, 1, Double),
                Err(InvalidUtf8 { offset: 1 })
            ));
            assert!(replay_string_unit(src, 1, src.len(), Double).is_none());
        }
        assert!(matches!(
            scan_string_character(br"x\x1", 1, Double),
            Err(HexDigitExpected { offset: 4 })
        ));
        assert!(replay_string_unit(br"x\x1", 1, 4, Double).is_none());
        assert!(matches!(
            scan_string_character(b"x", 2, Single),
            Err(InvalidPosition { offset: 2 })
        ));
    }
}
