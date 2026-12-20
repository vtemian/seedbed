use super::escape::{EscapeForm, escape_head, finish_escape};
use super::unicode::{id_continue, id_start};
use super::utf8::scan_source_character;
use crate::error::LexError;

fn in_ranges(ranges: &[(u32, u32)], code: u32) -> bool {
    let mut low = 0;
    let mut high = ranges.len();
    while low < high {
        let middle = low + (high - low) / 2;
        let range = ranges[middle];
        if code < range.0 {
            high = middle;
        } else if code > range.1 {
            low = middle + 1;
        } else {
            return true;
        }
    }
    false
}

fn ascii_start(code: u32) -> bool {
    matches!(code, 36 | 95 | 65..=90 | 97..=122)
}

#[must_use]
pub fn is_identifier_start(code: u32) -> bool {
    if code < 128 {
        return ascii_start(code);
    }
    in_ranges(id_start(code), code)
}

#[must_use]
pub fn is_identifier_part(code: u32) -> bool {
    if code < 128 {
        return ascii_start(code) || matches!(code, 48..=57);
    }
    in_ranges(id_continue(code), code)
}

pub struct IdentifierUnit {
    pub value: u32,
    pub next: usize,
    pub escape: Option<EscapeForm>,
}

#[derive(Clone, Copy)]
enum Place {
    Start,
    Part,
}

fn accepts(place: Place, value: u32) -> bool {
    match place {
        Place::Start => is_identifier_start(value),
        Place::Part => is_identifier_part(value),
    }
}

fn escaped_unit(
    bytes: &[u8],
    pos: usize,
    place: Place,
) -> Result<Option<IdentifierUnit>, LexError> {
    let Some((form, digits)) = escape_head(bytes, pos) else {
        return Ok(None);
    };
    if !accepts(place, digits.value) {
        return Ok(None);
    }
    let Some(step) = finish_escape(bytes, form, &digits) else {
        let offset = digits.next;
        if offset == bytes.len() {
            return Err(LexError::UnexpectedEndOfText { offset });
        }
        return Err(LexError::UnterminatedUnicodeEscape { offset });
    };
    Ok(Some(IdentifierUnit {
        value: step.value,
        next: step.next,
        escape: Some(step.form),
    }))
}

fn identifier_unit(
    bytes: &[u8],
    pos: usize,
    place: Place,
) -> Result<Option<IdentifierUnit>, LexError> {
    let Some(step) = scan_source_character(bytes, pos)? else {
        return Ok(None);
    };
    if step.value == 92 {
        return escaped_unit(bytes, pos, place);
    }
    if !accepts(place, step.value) {
        return Ok(None);
    }
    Ok(Some(IdentifierUnit {
        value: step.value,
        next: step.next,
        escape: None,
    }))
}

pub fn scan_identifier_start(bytes: &[u8], pos: usize) -> Result<Option<IdentifierUnit>, LexError> {
    identifier_unit(bytes, pos, Place::Start)
}

pub fn scan_identifier_part(bytes: &[u8], pos: usize) -> Result<Option<IdentifierUnit>, LexError> {
    identifier_unit(bytes, pos, Place::Part)
}

#[cfg(test)]
mod tests {
    use super::{
        IdentifierUnit, in_ranges, is_identifier_part, is_identifier_start, scan_identifier_part,
        scan_identifier_start,
    };
    use crate::{EscapeForm, LexError};

    #[test]
    fn binary_search_preserves_both_endpoints_and_gaps() {
        let ranges = [(0, 0), (3, 5), (9, 10), (u32::MAX, u32::MAX)];
        for code in [0, 3, 4, 5, 9, 10, u32::MAX] {
            assert!(in_ranges(&ranges, code));
        }
        for code in [1, 2, 6, 8, 11, u32::MAX - 1] {
            assert!(!in_ranges(&ranges, code));
        }
        assert!(!in_ranges(&[], 0));
    }

    #[test]
    fn identifier_classes_include_the_language_additions_and_unicode_id() {
        for code in [36, 65, 95, 122, 0x309B, 0x1_0400, 0x2_EBF0, 0x3_23AF] {
            assert!(is_identifier_start(code));
            assert!(is_identifier_part(code));
        }
        for code in [
            48, 57, 0xB7, 0x301, 0x200C, 0x200D, 0x30FB, 0xFF65, 0xE_01EF,
        ] {
            assert!(!is_identifier_start(code));
            assert!(is_identifier_part(code));
        }
        for code in [
            0,
            35,
            45,
            58,
            127,
            128,
            0x1C89,
            0xD800,
            0x3_23B0,
            0x11_0000,
            u32::MAX,
        ] {
            assert!(!is_identifier_start(code));
            assert!(!is_identifier_part(code));
        }
    }

    #[test]
    fn every_start_is_a_continuation() {
        let mut starts = 0;
        let mut parts = 0;
        for code in 0..=0x10_FFFF {
            let start = is_identifier_start(code);
            let part = is_identifier_part(code);
            assert!(!start || part, "U+{code:04X}");
            starts += u32::from(start);
            parts += u32::from(part);
        }
        assert_eq!((starts, parts), (136_969, 140_109));
    }

    #[test]
    fn identifier_units_preserve_escape_form_and_byte_offsets() {
        for scan in [scan_identifier_start, scan_identifier_part] {
            assert!(matches!(
                scan("x𐐀z".as_bytes(), 1),
                Ok(Some(IdentifierUnit {
                    value: 0x1_0400,
                    next: 5,
                    escape: None
                }))
            ));
            assert!(matches!(
                scan(br"x\u0024z", 1),
                Ok(Some(IdentifierUnit {
                    value: 36,
                    next: 7,
                    escape: Some(EscapeForm::Fixed)
                }))
            ));
            assert!(matches!(
                scan(br"x\u{10400}z", 1),
                Ok(Some(IdentifierUnit {
                    value: 0x1_0400,
                    next: 10,
                    escape: Some(EscapeForm::Braced)
                }))
            ));
        }
    }

    #[test]
    fn continuation_only_units_are_checked_after_decoding() {
        for (src, code) in [
            ("0", 48),
            (r"\u{30}", 48),
            ("\u{301}", 0x301),
            (r"\u0301", 0x301),
            ("\u{200c}", 0x200c),
            (r"\u{200D}", 0x200d),
        ] {
            assert!(matches!(scan_identifier_start(src.as_bytes(), 0), Ok(None)));
            assert!(matches!(
                scan_identifier_part(src.as_bytes(), 0),
                Ok(Some(unit)) if unit.value == code && unit.next == src.len()
            ));
        }
    }

    #[test]
    fn incomplete_braced_escape_requires_an_allowed_code_point() {
        assert!(matches!(scan_identifier_start(br"\u{30", 0), Ok(None)));
        assert!(matches!(
            scan_identifier_part(br"\u{30", 0),
            Err(LexError::UnexpectedEndOfText { offset: 5 })
        ));
        assert!(matches!(
            scan_identifier_start(br"x\u{61G}", 1),
            Err(LexError::UnterminatedUnicodeEscape { offset: 6 })
        ));
    }

    #[test]
    fn invalid_units_and_eof_differ_from_source_errors() {
        for scan in [scan_identifier_start, scan_identifier_part] {
            for src in [
                "-",
                r"\u002D",
                r"\uD800",
                r"\u{DFFF}",
                r"\uD801\uDC00",
                r"\u00",
                r"\u{}",
                r"\u{110000}",
            ] {
                assert!(matches!(scan(src.as_bytes(), 0), Ok(None)));
            }
            assert!(matches!(scan(b"x", 1), Ok(None)));
            assert!(matches!(
                scan(b"x", 2),
                Err(LexError::InvalidPosition { offset: 2 })
            ));
            assert!(matches!(
                scan(b"x\xe2\x80", 1),
                Err(LexError::InvalidUtf8 { offset: 1 })
            ));
        }
    }
}
