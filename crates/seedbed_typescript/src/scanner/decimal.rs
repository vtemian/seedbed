use super::digits::{DigitRun, Radix, scan_digits};
use super::match_byte;
use super::number::required_digits;
use crate::error::LexError;
use crate::source::read_byte;

pub fn scan_decimal_integer(bytes: &[u8], pos: usize) -> Result<Option<DigitRun>, LexError> {
    let Some(first) = read_byte(bytes, pos) else {
        return Ok(None);
    };
    if first.value == b'0' {
        if match_byte(bytes, first.next, b'_').is_some() {
            return Err(LexError::NumericSeparator { offset: first.next });
        }
        return Ok(Some(DigitRun {
            stop: first.next,
            separated: false,
        }));
    }
    if Radix::Decimal.accepts(first.value) {
        scan_digits(bytes, pos, Radix::Decimal)
    } else {
        Ok(None)
    }
}

pub fn scan_fraction(bytes: &[u8], pos: usize) -> Result<Option<DigitRun>, LexError> {
    let Some(start) = match_byte(bytes, pos, b'.') else {
        return Ok(None);
    };
    match scan_digits(bytes, start, Radix::Decimal)? {
        None => Ok(Some(DigitRun {
            stop: start,
            separated: false,
        })),
        Some(run) => Ok(Some(run)),
    }
}

#[derive(Clone, Copy)]
pub enum ExponentSign {
    Unsigned,
    Plus,
    Minus,
}

pub struct Exponent {
    pub stop: usize,
    pub separated: bool,
    pub sign: ExponentSign,
}

fn exponent_sign(bytes: &[u8], pos: usize) -> (ExponentSign, usize) {
    let Some(sign) = read_byte(bytes, pos) else {
        return (ExponentSign::Unsigned, pos);
    };
    if sign.value == b'+' {
        (ExponentSign::Plus, sign.next)
    } else if sign.value == b'-' {
        (ExponentSign::Minus, sign.next)
    } else {
        (ExponentSign::Unsigned, pos)
    }
}

pub fn scan_exponent(bytes: &[u8], pos: usize) -> Result<Option<Exponent>, LexError> {
    let Some(first) = read_byte(bytes, pos) else {
        return Ok(None);
    };
    if !matches!(first.value, b'E' | b'e') {
        return Ok(None);
    }
    let (sign, start) = exponent_sign(bytes, first.next);
    let run = required_digits(bytes, start, Radix::Decimal)?;
    Ok(Some(Exponent {
        stop: run.stop,
        separated: run.separated,
        sign,
    }))
}

pub struct LegacyInteger {
    pub stop: usize,
    pub octal: bool,
}

#[must_use]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub fn scan_legacy_integer(bytes: &[u8], pos: usize) -> Option<LegacyInteger> {
    let Some(first) = read_byte(bytes, pos) else {
        return None;
    };
    if first.value != b'0' {
        return None;
    }
    let Some(second) = read_byte(bytes, first.next) else {
        return None;
    };
    if !Radix::Decimal.accepts(second.value) {
        return None;
    }
    let mut octal = Radix::Octal.accepts(second.value);
    let mut stop = second.next;
    while let Some(digit) = read_byte(bytes, stop) {
        if !Radix::Decimal.accepts(digit.value) {
            break;
        }
        octal = octal && Radix::Octal.accepts(digit.value);
        stop = digit.next;
    }
    Some(LegacyInteger { stop, octal })
}

#[cfg(test)]
mod tests {
    use super::{
        DigitRun, Exponent, ExponentSign, LegacyInteger, LexError, scan_decimal_integer,
        scan_exponent, scan_fraction, scan_legacy_integer,
    };

    #[test]
    fn zero_is_a_whole_part_on_its_own() {
        assert!(matches!(
            scan_decimal_integer(b"x08", 1),
            Ok(Some(DigitRun {
                stop: 2,
                separated: false
            }))
        ));
        assert!(matches!(
            scan_decimal_integer(b"x0_8", 1),
            Err(LexError::NumericSeparator { offset: 2 })
        ));
        assert!(matches!(scan_decimal_integer(b"_8", 0), Ok(None)));
        assert!(matches!(
            scan_decimal_integer(b"12_3.4", 0),
            Ok(Some(DigitRun {
                stop: 4,
                separated: true
            }))
        ));
    }

    #[test]
    fn a_fraction_can_be_empty_but_an_exponent_needs_digits() {
        assert!(matches!(
            scan_fraction(b"1.e2", 1),
            Ok(Some(DigitRun {
                stop: 2,
                separated: false
            }))
        ));
        assert!(matches!(
            scan_fraction(b"1._2", 1),
            Err(LexError::NumericSeparator { offset: 2 })
        ));
        assert!(matches!(
            scan_exponent(b"1.e+", 2),
            Err(LexError::DigitExpected { offset: 4 })
        ));
        assert!(matches!(
            scan_exponent(b"1E-2_3;", 1),
            Ok(Some(Exponent {
                stop: 6,
                separated: true,
                sign: ExponentSign::Minus
            }))
        ));
    }

    #[test]
    fn legacy_classification_stops_before_a_separator_or_fraction() {
        for (src, end, expected) in [
            ("x07_8", 3, true),
            ("x0007.", 5, true),
            ("x0780", 5, false),
            ("x090e0", 4, false),
        ] {
            assert!(matches!(scan_legacy_integer(src.as_bytes(), 1),
                Some(LegacyInteger { stop, octal }) if stop == end && octal == expected));
        }
        for src in ["0", "0e1", "0_1", "0x0", "12"] {
            assert!(scan_legacy_integer(src.as_bytes(), 0).is_none());
        }
    }
}
