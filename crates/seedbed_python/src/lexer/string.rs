use crate::error::LexError;
use crate::lexer::cursor::{byte_at, is_line_end};
use crate::lexer::interpolated_string::Interpolation;
use crate::lexer::name::decode;

const BYTES: u8 = 1;
const RAW: u8 = 2;
const UNICODE: u8 = 4;
const FORMAT: u8 = 8;
const TEMPLATE: u8 = 16;
const BYTES_RAW: u8 = 3;
const FORMAT_RAW: u8 = 10;
const TEMPLATE_RAW: u8 = 18;

#[derive(Clone, Copy)]
pub(crate) enum Literal {
    Text,
    Bytes,
}

pub(crate) fn is_quote(byte: u8) -> bool {
    byte == b'\'' || byte == b'"'
}

pub(crate) fn scan_prefix(source: &[u8], start: usize) -> (usize, u8) {
    let mut pos = start;
    let mut seen = 0;
    while pos < source.len() {
        let letter = prefix_letter(source[pos]);
        if letter == 0 || seen & letter != 0 {
            return (pos, seen);
        }
        seen |= letter;
        pos += 1;
    }
    (pos, seen)
}

pub(super) fn prefix_letter(byte: u8) -> u8 {
    match byte {
        b'b' | b'B' => BYTES,
        b'r' | b'R' => RAW,
        b'u' | b'U' => UNICODE,
        b'f' | b'F' => FORMAT,
        b't' | b'T' => TEMPLATE,
        _ => 0,
    }
}

fn literal(prefix: u8) -> Option<Literal> {
    if prefix == 0 || prefix == RAW || prefix == UNICODE {
        Some(Literal::Text)
    } else if prefix == BYTES || prefix == BYTES_RAW {
        Some(Literal::Bytes)
    } else {
        None
    }
}

pub(crate) fn interpolation(prefix: u8) -> Option<(Interpolation, bool)> {
    if prefix == FORMAT {
        Some((Interpolation::Format, false))
    } else if prefix == FORMAT_RAW {
        Some((Interpolation::Format, true))
    } else if prefix == TEMPLATE {
        Some((Interpolation::Template, false))
    } else if prefix == TEMPLATE_RAW {
        Some((Interpolation::Template, true))
    } else {
        None
    }
}

pub(crate) fn lex_string(
    source: &[u8],
    start: usize,
    quote_at: usize,
    prefix: u8,
) -> Result<usize, LexError> {
    let Some(kind) = literal(prefix) else {
        return Err(LexError::UnexpectedByte { offset: start });
    };
    let quote = source[quote_at];
    if byte_at(source, quote_at + 1) == quote && byte_at(source, quote_at + 2) == quote {
        scan_triple(source, quote_at, kind)
    } else {
        scan_single(source, quote_at, kind)
    }
}

fn unterminated(quote_at: usize) -> LexError {
    LexError::UnexpectedByte { offset: quote_at }
}

fn scan_single(source: &[u8], quote_at: usize, kind: Literal) -> Result<usize, LexError> {
    let quote = source[quote_at];
    let mut pos = quote_at + 1;
    while pos < source.len() {
        let byte = source[pos];
        if byte == quote {
            return Ok(pos + 1);
        }
        if is_line_end(byte) {
            return Err(unterminated(quote_at));
        }
        pos = skip_character(source, pos, quote_at, kind)?;
    }
    Err(unterminated(quote_at))
}

const TRIPLE_BLOCK: usize = 16;

fn plain_block(source: &[u8], pos: usize, quote: u8) -> bool {
    let mut plain = true;
    let mut i = 0;
    while i < TRIPLE_BLOCK {
        let byte = source[pos + i];
        if byte >= 0x80 || byte == quote || byte == b'\\' || byte == b'\r' {
            plain = false;
        }
        i += 1;
    }
    plain
}

fn triple_block(source: &[u8], pos: usize, quote: u8, window: usize) -> (usize, bool) {
    if pos < window || source.len() - pos < TRIPLE_BLOCK {
        return (window, false);
    }
    (pos + TRIPLE_BLOCK, plain_block(source, pos, quote))
}

fn scan_triple(source: &[u8], quote_at: usize, kind: Literal) -> Result<usize, LexError> {
    let quote = source[quote_at];
    let mut pos = quote_at + 3;
    let mut window = pos;
    while pos < source.len() {
        let (next, plain) = triple_block(source, pos, quote, window);
        window = next;
        if plain {
            pos = next;
            continue;
        }
        if source[pos] == quote
            && byte_at(source, pos + 1) == quote
            && byte_at(source, pos + 2) == quote
        {
            return Ok(pos + 3);
        }
        pos = skip_character(source, pos, quote_at, kind)?;
    }
    Err(unterminated(quote_at))
}

fn skip_character(
    source: &[u8],
    pos: usize,
    quote_at: usize,
    kind: Literal,
) -> Result<usize, LexError> {
    if source[pos] != b'\\' {
        return character_end(source, pos, kind);
    }
    let next = pos + 1;
    if next >= source.len() {
        return Err(unterminated(quote_at));
    }
    character_end(source, next, kind)
}

pub(crate) fn character_end(source: &[u8], pos: usize, kind: Literal) -> Result<usize, LexError> {
    let byte = source[pos];
    if byte == b'\r' && byte_at(source, pos + 1) == b'\n' {
        return Ok(pos + 2);
    }
    if byte < 0x80 {
        return Ok(pos + 1);
    }
    match kind {
        Literal::Bytes => Err(LexError::UnexpectedByte { offset: pos }),
        Literal::Text => match decode(source, pos) {
            Some((_, width)) => Ok(pos + width),
            None => Err(LexError::UnexpectedByte { offset: pos }),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::{LexError, Literal, scan_triple, triple_block};
    use alloc::format;

    #[test]
    fn triple_blocks_only_skip_ordinary_ascii() {
        for i in 0..16 {
            for b in 0..=u8::MAX {
                let mut src = [b'a'; 16];
                src[i] = b;
                let plain = b < 0x80 && !matches!(b, b'"' | b'\\' | b'\r');
                assert_eq!(triple_block(&src, 0, b'"', 0), (16, plain));
            }
        }
        assert_eq!(triple_block(&[b'a'; 15], 0, b'"', 0), (0, false));
        assert_eq!(triple_block(&[b'a'; 20], 1, b'"', 16), (16, false));
    }

    #[test]
    fn triple_blocks_preserve_terminators_escapes_and_errors() {
        for n in 0..=33 {
            let pad = "a".repeat(n);
            for tail in ["", "\r\n", "\\'''b", "é", "''b", "\\\r\n"] {
                let src = format!("'''{pad}{tail}'''trailing text");
                assert!(matches!(scan_triple(src.as_bytes(), 0, Literal::Text),
                    Ok(end) if end == 6 + n + tail.len()));
            }
            let src = format!("'''{pad}é'''");
            assert!(matches!(scan_triple(src.as_bytes(), 0, Literal::Bytes),
                Err(LexError::UnexpectedByte{offset}) if offset == 3 + n));
            let src = format!("'''{pad}\\'''");
            assert!(matches!(
                scan_triple(src.as_bytes(), 0, Literal::Text),
                Err(LexError::UnexpectedByte { offset: 0 })
            ));
        }
    }
}
