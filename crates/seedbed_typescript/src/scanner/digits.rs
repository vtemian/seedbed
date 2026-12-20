use super::escape::hex_digit;
use crate::error::LexError;
use crate::source::read_byte;

#[derive(Clone, Copy)]
pub enum Radix {
    Binary,
    Octal,
    Decimal,
    Hex,
}

impl Radix {
    pub(super) fn accepts(self, byte: u8) -> bool {
        let Some(value) = hex_digit(byte) else {
            return false;
        };
        let base = match self {
            Self::Binary => 2,
            Self::Octal => 8,
            Self::Decimal => 10,
            Self::Hex => 16,
        };
        value < base
    }
}

pub struct DigitRun {
    pub stop: usize,
    pub separated: bool,
}

pub fn scan_digits(bytes: &[u8], pos: usize, radix: Radix) -> Result<Option<DigitRun>, LexError> {
    let Some(first) = read_byte(bytes, pos) else {
        return Ok(None);
    };
    if first.value == b'_' {
        return Err(LexError::NumericSeparator { offset: pos });
    }
    if !radix.accepts(first.value) {
        return Ok(None);
    }
    let mut stop = first.next;
    let mut separated = false;
    loop {
        let Some(current) = read_byte(bytes, stop) else {
            return Ok(Some(DigitRun { stop, separated }));
        };
        if current.value == b'_' {
            let Some(digit) = read_byte(bytes, current.next) else {
                return Err(LexError::NumericSeparator { offset: stop });
            };
            if digit.value == b'_' {
                return Err(LexError::ConsecutiveNumericSeparators {
                    offset: current.next,
                });
            }
            if !radix.accepts(digit.value) {
                return Err(LexError::NumericSeparator { offset: stop });
            }
            separated = true;
            stop = digit.next;
            continue;
        }
        if !radix.accepts(current.value) {
            return Ok(Some(DigitRun { stop, separated }));
        }
        stop = current.next;
    }
}

#[cfg(test)]
mod tests {
    use super::Radix::{Binary, Decimal, Hex, Octal};
    use super::{DigitRun, LexError, Radix, scan_digits};

    fn check_bytes(radix: Radix, base: u32) {
        for b in 0..=u8::MAX {
            let read = scan_digits(&[0, b], 1, radix);
            if b == b'_' {
                assert!(matches!(
                    read,
                    Err(LexError::NumericSeparator { offset: 1 })
                ));
            } else if char::from(b).is_digit(base) {
                assert!(matches!(
                    read,
                    Ok(Some(DigitRun {
                        stop: 2,
                        separated: false
                    }))
                ));
            } else {
                assert!(matches!(read, Ok(None)));
            }
        }
    }

    #[test]
    fn first_byte_uses_the_selected_radix() {
        for (radix, base) in [(Binary, 2), (Octal, 8), (Decimal, 10), (Hex, 16)] {
            check_bytes(radix, base);
        }
        assert!(matches!(scan_digits(b"1", 1, Decimal), Ok(None)));
        assert!(matches!(scan_digits(b"1", usize::MAX, Decimal), Ok(None)));
    }

    #[test]
    fn separated_runs_stop_at_the_boundary_or_first_bad_separator() {
        for (radix, src, end) in [
            (Binary, "x1_0_12", 6),
            (Octal, "x7_08", 4),
            (Decimal, "x12_3e", 5),
            (Hex, "xa_Ffn", 5),
        ] {
            assert!(matches!(
                scan_digits(src.as_bytes(), 1, radix),
                Ok(Some(DigitRun { stop, separated: true })) if stop == end
            ));
        }
        for src in ["x1_0_", "x1_0_2", "x1_0_π"] {
            assert!(matches!(
                scan_digits(src.as_bytes(), 1, Binary),
                Err(LexError::NumericSeparator { offset: 4 })
            ));
        }
        assert!(matches!(
            scan_digits(b"x1_0___", 1, Binary),
            Err(LexError::ConsecutiveNumericSeparators { offset: 5 })
        ));
    }
}
