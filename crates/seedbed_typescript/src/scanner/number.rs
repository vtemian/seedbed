use super::digits::{DigitRun, Radix, scan_digits};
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

#[cfg(test)]
mod tests {
    use super::{DigitRun, LexError, scan_binary_integer, scan_hex_integer, scan_octal_integer};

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
