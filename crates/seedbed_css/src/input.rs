#[derive(Clone, Copy)]
pub struct Scalar {
    pub value: u32,
    pub next: usize,
}

fn byte_at(source: &[u8], pos: usize) -> u8 {
    if pos < source.len() { source[pos] } else { 0 }
}

fn decode(source: &[u8], pos: usize) -> Option<(u32, usize)> {
    let first = byte_at(source, pos);
    match first {
        0xC2..=0xDF => decode_two(source, pos, first),
        0xE0..=0xEF => decode_three(source, pos, first),
        0xF0..=0xF4 => decode_four(source, pos, first),
        _ => None,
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

fn decode_two(source: &[u8], pos: usize, first: u8) -> Option<(u32, usize)> {
    let second = byte_at(source, pos + 1);
    if !is_continuation(second) {
        return None;
    }
    let code = (u32::from(first) - 0xC0) * 0x40 + payload(second);
    Some((code, 2))
}

fn decode_three(source: &[u8], pos: usize, first: u8) -> Option<(u32, usize)> {
    let second = byte_at(source, pos + 1);
    if !second_in_range(first, second) {
        return None;
    }
    let third = byte_at(source, pos + 2);
    if !is_continuation(third) {
        return None;
    }
    let code = (u32::from(first) - 0xE0) * 0x1000 + payload(second) * 0x40 + payload(third);
    Some((code, 3))
}

fn decode_four(source: &[u8], pos: usize, first: u8) -> Option<(u32, usize)> {
    let second = byte_at(source, pos + 1);
    if !second_in_range(first, second) {
        return None;
    }
    let third = byte_at(source, pos + 2);
    if !is_continuation(third) {
        return None;
    }
    let fourth = byte_at(source, pos + 3);
    if !is_continuation(fourth) {
        return None;
    }
    let code = (u32::from(first) - 0xF0) * 0x4_0000
        + payload(second) * 0x1000
        + payload(third) * 0x40
        + payload(fourth);
    Some((code, 4))
}

fn decode_at(source: &[u8], pos: usize) -> Option<(u32, usize)> {
    let first = byte_at(source, pos);
    if first < 0x80 {
        Some((u32::from(first), 1))
    } else {
        decode(source, pos)
    }
}

fn normalize(value: u32) -> u32 {
    match value {
        0 => 0xFFFD,
        12 | 13 => 10,
        _ => value,
    }
}

#[must_use]
pub fn read_scalar(source: &[u8], pos: usize) -> Option<Scalar> {
    if pos >= source.len() {
        return None;
    }
    if byte_at(source, pos) == 13 && byte_at(source, pos + 1) == 10 {
        return Some(Scalar {
            value: 10,
            next: pos + 2,
        });
    }
    match decode_at(source, pos) {
        Some((value, width)) => Some(Scalar {
            value: normalize(value),
            next: pos + width,
        }),
        None => Some(Scalar {
            value: 0xFFFD,
            next: pos + 1,
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::read_scalar;

    fn read(source: &[u8], pos: usize) -> Option<(u32, usize)> {
        read_scalar(source, pos).map(|s| (s.value, s.next))
    }

    #[test]
    fn preprocessing_keeps_byte_boundaries() {
        let source = b"\0\r\n\x0c\r\xef\xbb\xbf";
        assert_eq!(read(source, 0), Some((0xFFFD, 1)));
        assert_eq!(read(source, 1), Some((10, 3)));
        assert_eq!(read(source, 2), Some((10, 3)));
        assert_eq!(read(source, 3), Some((10, 4)));
        assert_eq!(read(source, 4), Some((10, 5)));
        assert_eq!(read(source, 5), Some((0xFEFF, 8)));
        assert_eq!(read(source, 8), None);
        assert_eq!(read(source, usize::MAX), None);
    }

    #[test]
    fn malformed_sequences_advance_one_byte() {
        for bytes in [
            &b"\x80"[..],
            b"\xc0\xaf",
            b"\xe0\x9f\xbf",
            b"\xed\xa0\x80",
            b"\xf0\x8f\xbf\xbf",
            b"\xf4\x90\x80\x80",
        ] {
            for pos in 0..bytes.len() {
                assert_eq!(read(bytes, pos), Some((0xFFFD, pos + 1)));
            }
        }
    }

    #[test]
    fn every_unicode_scalar_and_truncation() {
        for ch in '\0'..=char::MAX {
            let mut buffer = [0; 4];
            let bytes = ch.encode_utf8(&mut buffer).as_bytes();
            let value = match ch {
                '\0' => 0xFFFD,
                '\x0c' | '\r' => 10,
                _ => u32::from(ch),
            };
            assert_eq!(read(bytes, 0), Some((value, bytes.len())));
            for end in 1..bytes.len() {
                assert_eq!(read(&bytes[..end], 0), Some((0xFFFD, 1)));
            }
        }
    }
}
