use super::match_byte;
use super::string_escape::{StringUnit, StringUnitKind, scan_escape_sequence};
use super::utf8::scan_source_character;
use crate::error::LexError;

#[derive(Clone, Copy)]
pub enum StringQuote {
    Single,
    Double,
}

impl StringQuote {
    fn byte(self) -> u8 {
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

pub enum Utf16Units {
    Empty,
    Single(u32),
    Pair(u32, u32),
}

pub struct DecodedUnit {
    pub units: Utf16Units,
    pub next: usize,
}

fn utf16(value: u32) -> Utf16Units {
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
        StringQuote, StringUnitKind, Utf16Units, replay_string_unit, scan_string_character, utf16,
    };
    use crate::error::LexError::{
        HexDigitExpected, InvalidPosition, InvalidUtf8, UnterminatedString,
    };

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
