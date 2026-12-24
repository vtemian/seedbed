use crate::error::LexError;
use crate::source::read_byte;

pub struct ScalarStep {
    pub value: u32,
    pub next: usize,
}

pub fn scan_source_character(bytes: &[u8], pos: usize) -> Result<Option<ScalarStep>, LexError> {
    if bytes.len() < pos {
        return Err(LexError::InvalidPosition { offset: pos });
    }
    if pos == bytes.len() {
        return Ok(None);
    }
    let Some((value, width)) = scan_utf8_sequence(bytes, pos) else {
        return Err(LexError::InvalidUtf8 { offset: pos });
    };
    Ok(Some(ScalarStep {
        value,
        next: pos + width,
    }))
}

pub fn validate_utf8(bytes: &[u8], mut pos: usize) -> Result<(), LexError> {
    loop {
        match scan_source_character(bytes, pos) {
            Ok(Some(step)) => pos = step.next,
            Ok(None) => return Ok(()),
            Err(error) => return Err(error),
        }
    }
}

#[must_use]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub fn scan_utf8_sequence(bytes: &[u8], pos: usize) -> Option<(u32, usize)> {
    let Some(first) = read_byte(bytes, pos) else {
        return None;
    };
    let byte = first.value;
    if byte < 0x80 {
        Some((u32::from(byte), 1))
    } else if byte < 0xC2 {
        None
    } else if byte < 0xE0 {
        decode_two(bytes, pos, byte)
    } else if byte < 0xF0 {
        decode_three(bytes, pos, byte)
    } else if byte <= 0xF4 {
        decode_four(bytes, pos, byte)
    } else {
        None
    }
}

fn tail_byte(bytes: &[u8], pos: usize) -> u8 {
    match read_byte(bytes, pos) {
        Some(step) => step.value,
        None => 0,
    }
}

fn is_continuation(byte: u8) -> bool {
    matches!(byte, 0x80..=0xBF)
}

fn second_in_range(first: u8, second: u8) -> bool {
    match first {
        0xE0 => matches!(second, 0xA0..=0xBF),
        0xED => matches!(second, 0x80..=0x9F),
        0xF0 => matches!(second, 0x90..=0xBF),
        0xF4 => matches!(second, 0x80..=0x8F),
        _ => is_continuation(second),
    }
}

fn payload(byte: u8) -> u32 {
    u32::from(byte) - 0x80
}

fn decode_two(bytes: &[u8], pos: usize, first: u8) -> Option<(u32, usize)> {
    let second = tail_byte(bytes, pos + 1);
    if !is_continuation(second) {
        return None;
    }
    let code = (u32::from(first) - 0xC0) * 0x40 + payload(second);
    Some((code, 2))
}

fn decode_three(bytes: &[u8], pos: usize, first: u8) -> Option<(u32, usize)> {
    let second = tail_byte(bytes, pos + 1);
    if !second_in_range(first, second) {
        return None;
    }
    let third = tail_byte(bytes, pos + 2);
    if !is_continuation(third) {
        return None;
    }
    let code = (u32::from(first) - 0xE0) * 0x1000 + payload(second) * 0x40 + payload(third);
    Some((code, 3))
}

fn decode_four(bytes: &[u8], pos: usize, first: u8) -> Option<(u32, usize)> {
    let second = tail_byte(bytes, pos + 1);
    if !second_in_range(first, second) {
        return None;
    }
    let third = tail_byte(bytes, pos + 2);
    if !is_continuation(third) {
        return None;
    }
    let fourth = tail_byte(bytes, pos + 3);
    if !is_continuation(fourth) {
        return None;
    }
    let code = (u32::from(first) - 0xF0) * 0x4_0000
        + payload(second) * 0x1000
        + payload(third) * 0x40
        + payload(fourth);
    Some((code, 4))
}
