use crate::error::LexError;
use crate::lexer::cursor::{byte_at, is_digit, is_name_continue};

#[derive(Clone, Copy)]
enum Radix {
    Binary,
    Octal,
    Decimal,
    Hex,
}

pub(crate) fn starts_number(source: &[u8], start: usize) -> bool {
    let first = source[start];
    is_digit(first) || (first == b'.' && is_digit(byte_at(source, start + 1)))
}

pub(crate) fn lex_number(source: &[u8], start: usize) -> Result<usize, LexError> {
    let first = source[start];
    if first == b'.' {
        return lex_fraction(source, start + 1);
    }
    let radix = if first == b'0' {
        prefix_radix(byte_at(source, start + 1))
    } else {
        None
    };
    match radix {
        Some(radix) => lex_prefixed(source, start + 2, radix),
        None => lex_decimal(source, start),
    }
}

fn invalid(offset: usize) -> LexError {
    LexError::UnexpectedByte { offset }
}

fn prefix_radix(byte: u8) -> Option<Radix> {
    match byte {
        b'b' | b'B' => Some(Radix::Binary),
        b'o' | b'O' => Some(Radix::Octal),
        b'x' | b'X' => Some(Radix::Hex),
        _ => None,
    }
}

fn in_radix(radix: Radix, byte: u8) -> bool {
    match radix {
        Radix::Binary => matches!(byte, b'0'..=b'1'),
        Radix::Octal => matches!(byte, b'0'..=b'7'),
        Radix::Decimal => is_digit(byte),
        Radix::Hex => is_hex_digit(byte),
    }
}

#[expect(
    clippy::manual_is_ascii_check,
    reason = "Aeneas has no model for is_ascii_hexdigit"
)]
fn is_hex_digit(byte: u8) -> bool {
    matches!(byte, b'0'..=b'9' | b'a'..=b'f' | b'A'..=b'F')
}

fn scan_radix(source: &[u8], start: usize, radix: Radix) -> usize {
    let mut pos = start;
    while pos < source.len() && in_radix(radix, source[pos]) {
        pos += 1;
    }
    pos
}

fn scan_groups(source: &[u8], start: usize, radix: Radix) -> Result<usize, LexError> {
    let mut pos = scan_radix(source, start, radix);
    while pos < source.len() && source[pos] == b'_' {
        if !in_radix(radix, byte_at(source, pos + 1)) {
            return Err(invalid(pos));
        }
        pos = scan_radix(source, pos + 1, radix);
    }
    Ok(pos)
}

fn skip_byte(source: &[u8], pos: usize, lower: u8, upper: u8) -> usize {
    if pos < source.len() && (source[pos] == lower || source[pos] == upper) {
        pos + 1
    } else {
        pos
    }
}

fn lex_prefixed(source: &[u8], start: usize, radix: Radix) -> Result<usize, LexError> {
    let first = skip_byte(source, start, b'_', b'_');
    if !in_radix(radix, byte_at(source, first)) {
        return Err(invalid(first));
    }
    let end = scan_groups(source, first, radix)?;
    if is_digit(byte_at(source, end)) {
        return Err(invalid(end));
    }
    end_of_number(source, end)
}

fn lex_decimal(source: &[u8], start: usize) -> Result<usize, LexError> {
    let end = scan_groups(source, start + 1, Radix::Decimal)?;
    if !is_float_tail(byte_at(source, end))
        && source[start] == b'0'
        && !only_zeros(source, start, end)
    {
        return Err(invalid(start));
    }
    let after = skip_byte(source, end, b'.', b'.');
    if after > end {
        return lex_fraction(source, after);
    }
    lex_exponent(source, end)
}

fn is_float_tail(byte: u8) -> bool {
    matches!(byte, b'.' | b'e' | b'E' | b'j' | b'J')
}

pub(crate) fn only_zeros(source: &[u8], start: usize, end: usize) -> bool {
    let mut pos = start;
    while pos < end {
        if source[pos] != b'0' && source[pos] != b'_' {
            return false;
        }
        pos += 1;
    }
    true
}

fn lex_fraction(source: &[u8], start: usize) -> Result<usize, LexError> {
    let end = if is_digit(byte_at(source, start)) {
        scan_groups(source, start, Radix::Decimal)?
    } else {
        start
    };
    lex_exponent(source, end)
}

fn lex_exponent(source: &[u8], start: usize) -> Result<usize, LexError> {
    let after = skip_byte(source, start, b'e', b'E');
    if after == start {
        return lex_imaginary(source, start);
    }
    let digits = skip_byte(source, after, b'+', b'-');
    if is_digit(byte_at(source, digits)) {
        let end = scan_groups(source, digits, Radix::Decimal)?;
        return lex_imaginary(source, end);
    }
    if digits > after {
        return Err(invalid(digits));
    }
    end_of_number(source, start)
}

fn lex_imaginary(source: &[u8], start: usize) -> Result<usize, LexError> {
    end_of_number(source, skip_byte(source, start, b'j', b'J'))
}

fn end_of_number(source: &[u8], end: usize) -> Result<usize, LexError> {
    if keyword_follows(source, end) || !is_name_continue(byte_at(source, end)) {
        Ok(end)
    } else {
        Err(invalid(end))
    }
}

fn keyword_follows(source: &[u8], pos: usize) -> bool {
    word_at(source, pos, b"and")
        || word_at(source, pos, b"else")
        || word_at(source, pos, b"for")
        || word_at(source, pos, b"not")
        || word_at(source, pos, b"or")
        || starts_with(source, pos, b"if")
        || starts_with(source, pos, b"in")
        || starts_with(source, pos, b"is")
}

fn word_at(source: &[u8], pos: usize, word: &[u8]) -> bool {
    if !starts_with(source, pos, word) {
        return false;
    }
    let next = byte_at(source, pos + word.len());
    next < 128 && !is_name_continue(next)
}

fn starts_with(source: &[u8], pos: usize, word: &[u8]) -> bool {
    if pos > source.len() || source.len() - pos < word.len() {
        return false;
    }
    let mut index = 0;
    while index < word.len() {
        if source[pos + index] != word[index] {
            return false;
        }
        index += 1;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::{LexError, end_of_number, lex_number};

    #[test]
    fn number_boundary_checks_every_following_byte() {
        assert!(matches!(end_of_number(b"7", 1), Ok(1)));
        for byte in u8::MIN..=u8::MAX {
            let result = end_of_number(&[b'7', byte], 1);
            if byte.is_ascii_alphanumeric() || byte == b'_' {
                assert!(matches!(
                    result,
                    Err(LexError::UnexpectedByte { offset: 1 })
                ));
            } else {
                assert!(matches!(result, Ok(1)));
            }
        }
    }

    #[test]
    fn decimal_integers_keep_zero_errors_and_float_suffixes() {
        for value in ["0", "00", "0_0", "7", "12_345"] {
            let source = alloc::format!("x={value},");
            let end = source.len() - 1;
            assert!(matches!(lex_number(source.as_bytes(), 2), Ok(n) if n == end));
        }
        for suffix in [".", "e3", "E+3", "j", "J"] {
            let source = alloc::format!("x=01{suffix}");
            assert!(matches!(lex_number(source.as_bytes(), 2), Ok(n) if n == source.len()));
        }
        for source in ["x=01", "x=0_1,", "x=01if", "x=01bad"] {
            assert!(matches!(
                lex_number(source.as_bytes(), 2),
                Err(LexError::UnexpectedByte { offset: 2 })
            ));
        }
    }

    #[test]
    fn keyword_exceptions_distinguish_words_from_prefixes() {
        for suffix in ["and", "else", "for", "not", "or", "if", "in", "is"] {
            let source = alloc::format!("0.5{suffix}+");
            assert!(matches!(lex_number(source.as_bytes(), 0), Ok(3)));
        }
        for suffix in ["if", "in", "is"] {
            for next in ["x", "_", "1", "π"] {
                let source = alloc::format!("0.5{suffix}{next}");
                assert!(matches!(lex_number(source.as_bytes(), 0), Ok(3)));
            }
        }
        for suffix in ["and", "else", "for", "not", "or"] {
            for next in ["x", "_", "1", "π"] {
                let source = alloc::format!("0.5{suffix}{next}");
                assert!(matches!(
                    lex_number(source.as_bytes(), 0),
                    Err(LexError::UnexpectedByte { offset: 3 })
                ));
            }
        }
    }
}
