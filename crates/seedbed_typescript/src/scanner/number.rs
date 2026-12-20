use super::decimal::{DecimalBody, ExponentSign, decimal_body};
use super::digits::{DigitRun, Radix, scan_digits};
use super::match_byte;
use super::name::scan_identifier_name;
use crate::error::LexError;
use crate::source::read_byte;

fn missing_digit(radix: Radix, offset: usize) -> LexError {
    match radix {
        Radix::Binary => LexError::BinaryDigitExpected { offset },
        Radix::Octal => LexError::OctalDigitExpected { offset },
        Radix::Decimal => LexError::DigitExpected { offset },
        Radix::Hex => LexError::HexDigitExpected { offset },
    }
}

pub(super) fn required_digits(
    bytes: &[u8],
    pos: usize,
    radix: Radix,
) -> Result<DigitRun, LexError> {
    match scan_digits(bytes, pos, radix)? {
        Some(run) => Ok(run),
        None => Err(missing_digit(radix, pos)),
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn integer_prefix(bytes: &[u8], pos: usize) -> Option<(Radix, usize)> {
    let Some(first) = read_byte(bytes, pos) else {
        return None;
    };
    if first.value != b'0' {
        return None;
    }
    let Some(marker) = read_byte(bytes, first.next) else {
        return None;
    };
    if marker.next >= bytes.len() {
        return None;
    }
    match marker.value {
        b'B' | b'b' => Some((Radix::Binary, marker.next)),
        b'O' | b'o' => Some((Radix::Octal, marker.next)),
        b'X' | b'x' => Some((Radix::Hex, marker.next)),
        _ => None,
    }
}

pub fn scan_binary_integer(bytes: &[u8], pos: usize) -> Result<Option<DigitRun>, LexError> {
    let Some((Radix::Binary, start)) = integer_prefix(bytes, pos) else {
        return Ok(None);
    };
    Ok(Some(required_digits(bytes, start, Radix::Binary)?))
}

pub fn scan_octal_integer(bytes: &[u8], pos: usize) -> Result<Option<DigitRun>, LexError> {
    let Some((Radix::Octal, start)) = integer_prefix(bytes, pos) else {
        return Ok(None);
    };
    Ok(Some(required_digits(bytes, start, Radix::Octal)?))
}

pub fn scan_hex_integer(bytes: &[u8], pos: usize) -> Result<Option<DigitRun>, LexError> {
    let Some((Radix::Hex, start)) = integer_prefix(bytes, pos) else {
        return Ok(None);
    };
    Ok(Some(required_digits(bytes, start, Radix::Hex)?))
}

pub struct NumericLiteral {
    pub stop: usize,
    pub radix: Radix,
    pub separated: bool,
    pub fraction: bool,
    pub exponent: Option<ExponentSign>,
    pub bigint: bool,
}

fn bigint_suffix(bytes: &[u8], pos: usize) -> (usize, bool) {
    match match_byte(bytes, pos, b'n') {
        Some(stop) => (stop, true),
        None => (pos, false),
    }
}

fn prefixed_number(bytes: &[u8], radix: Radix, run: &DigitRun) -> NumericLiteral {
    let (stop, bigint) = bigint_suffix(bytes, run.stop);
    NumericLiteral {
        stop,
        radix,
        separated: run.separated,
        fraction: false,
        exponent: None,
        bigint,
    }
}

fn decimal_number(bytes: &[u8], body: &DecimalBody) -> NumericLiteral {
    let (stop, bigint) = if body.fraction || body.exponent.is_some() {
        (body.stop, false)
    } else {
        bigint_suffix(bytes, body.stop)
    };
    NumericLiteral {
        stop,
        radix: Radix::Decimal,
        separated: body.separated,
        fraction: body.fraction,
        exponent: body.exponent,
        bigint,
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn numeric_boundary(bytes: &[u8], pos: usize, stop: usize, scientific: bool) -> Option<LexError> {
    let Some(first) = read_byte(bytes, stop) else {
        return None;
    };
    if first.value == b'\\' {
        return None;
    }
    let name = match scan_identifier_name(bytes, stop) {
        Ok(Some(name)) => name,
        Ok(None) => return None,
        Err(error) => return Some(error),
    };
    if first.value == b'n' && name.span.stop == first.next {
        if scientific {
            return Some(LexError::BigintExponent { offset: pos });
        }
        return Some(LexError::BigintFraction { offset: pos });
    }
    Some(LexError::IdentifierAfterNumber { offset: stop })
}

pub fn scan_numeric_literal(bytes: &[u8], pos: usize) -> Result<Option<NumericLiteral>, LexError> {
    if let Some((radix, start)) = integer_prefix(bytes, pos) {
        let run = required_digits(bytes, start, radix)?;
        return Ok(Some(prefixed_number(bytes, radix, &run)));
    }
    let Some(body) = decimal_body(bytes, pos)? else {
        return Ok(None);
    };
    let scientific = !body.fraction && body.exponent.is_some();
    let number = decimal_number(bytes, &body);
    match numeric_boundary(bytes, pos, number.stop, scientific) {
        Some(error) => Err(error),
        None => Ok(Some(number)),
    }
}

pub fn scan_bigint(bytes: &[u8], pos: usize) -> Result<Option<NumericLiteral>, LexError> {
    match scan_numeric_literal(bytes, pos)? {
        Some(n) if n.bigint => Ok(Some(n)),
        _ => Ok(None),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        DigitRun, LexError, scan_bigint, scan_binary_integer, scan_hex_integer,
        scan_numeric_literal, scan_octal_integer,
    };

    #[test]
    fn legacy_diagnostics_respect_fraction_and_exponent_precedence() {
        assert!(matches!(
            scan_numeric_literal(b"x07e+", 1),
            Err(LexError::LegacyOctal { offset: 1 })
        ));
        assert!(matches!(
            scan_numeric_literal(b"x08e+", 1),
            Err(LexError::DigitExpected { offset: 5 })
        ));
        assert!(matches!(
            scan_numeric_literal(b"x08.3_", 1),
            Err(LexError::NumericSeparator { offset: 5 })
        ));
        assert!(matches!(
            scan_numeric_literal(b"x08e3", 1),
            Err(LexError::LeadingZero { offset: 1 })
        ));
    }

    #[test]
    fn bigint_preserves_the_decimal_boundary_error() {
        assert!(matches!(
            scan_bigint(b"1e2n", 0),
            Err(LexError::BigintExponent { offset: 0 })
        ));
        assert!(matches!(
            scan_bigint(b"1.e2n", 0),
            Err(LexError::BigintFraction { offset: 0 })
        ));
        assert!(matches!(
            scan_bigint(br"1.0n\u{61}", 0),
            Err(LexError::IdentifierAfterNumber { offset: 3 })
        ));
        assert!(matches!(scan_bigint(b"1.0", 0), Ok(None)));
        assert!(matches!(scan_bigint(b"0x1name", 0), Ok(Some(n)) if n.stop == 4 && n.bigint));
    }

    #[test]
    fn only_a_matching_prefix_with_a_third_byte_commits() {
        for src in ["", "0", "0b", "0O", "0x", "0d2", "1xA"] {
            assert!(matches!(scan_binary_integer(src.as_bytes(), 0), Ok(None)));
            assert!(matches!(scan_octal_integer(src.as_bytes(), 0), Ok(None)));
            assert!(matches!(scan_hex_integer(src.as_bytes(), 0), Ok(None)));
        }
        assert!(matches!(scan_binary_integer(b"0o8", 0), Ok(None)));
        assert!(matches!(scan_octal_integer(b"0x_", 0), Ok(None)));
        assert!(matches!(scan_hex_integer(b"0b2", 0), Ok(None)));
        assert!(matches!(scan_hex_integer(b"0xff", usize::MAX), Ok(None)));
    }

    #[test]
    fn the_integer_ends_before_a_suffix_or_an_out_of_base_digit() {
        assert!(matches!(
            scan_binary_integer(b"x0B102", 1),
            Ok(Some(DigitRun {
                stop: 5,
                separated: false
            }))
        ));
        assert!(matches!(
            scan_octal_integer(b"x0o7_78", 1),
            Ok(Some(DigitRun {
                stop: 6,
                separated: true
            }))
        ));
        assert!(matches!(
            scan_hex_integer(b"x0XaB_Cdn", 1),
            Ok(Some(DigitRun {
                stop: 8,
                separated: true
            }))
        ));
    }

    #[test]
    fn missing_digits_and_bad_separators_are_distinct() {
        assert!(matches!(
            scan_binary_integer(b"x0b2", 1),
            Err(LexError::BinaryDigitExpected { offset: 3 })
        ));
        assert!(matches!(
            scan_octal_integer(b"x0O8", 1),
            Err(LexError::OctalDigitExpected { offset: 3 })
        ));
        assert!(matches!(
            scan_hex_integer(b"x0x;", 1),
            Err(LexError::HexDigitExpected { offset: 3 })
        ));
        assert!(matches!(
            scan_hex_integer(b"x0x_3", 1),
            Err(LexError::NumericSeparator { offset: 3 })
        ));
        assert!(matches!(
            scan_binary_integer(b"x0b1__1", 1),
            Err(LexError::ConsecutiveNumericSeparators { offset: 5 })
        ));
    }
}
