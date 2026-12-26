use crate::error::LexError;
use crate::lexer::cursor::{byte_at, is_name_continue, is_name_start};
use crate::lexer::xid::{xid_continue, xid_start};

pub(crate) fn starts_name(byte: u8) -> bool {
    byte >= 0x80 || is_name_start(byte)
}

pub(crate) fn lex_name(source: &[u8], start: usize) -> Result<usize, LexError> {
    let width = start_width(source, start);
    if width == 0 {
        return Err(LexError::UnexpectedByte { offset: start });
    }
    Ok(scan_name(source, start + width))
}

const CONTINUATION_CLASS: [u8; 256] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0,
    0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1,
    0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
];

#[inline]
fn continuation_class(byte: u8) -> u8 {
    CONTINUATION_CLASS[usize::from(byte)]
}

pub(crate) fn scan_name(source: &[u8], start: usize) -> usize {
    let mut pos = start;
    while pos < source.len() {
        let class = continuation_class(source[pos]);
        if class == 1 {
            pos += 1;
            continue;
        }
        if class == 0 {
            return pos;
        }
        let width = continue_width(source, pos);
        if width == 0 {
            return pos;
        }
        pos += width;
    }
    pos
}

fn start_width(source: &[u8], pos: usize) -> usize {
    let byte = source[pos];
    if byte < 0x80 {
        return usize::from(is_name_start(byte));
    }
    let Some((code, width)) = decode(source, pos) else {
        return 0;
    };
    if in_ranges(xid_start(code), code) {
        width
    } else {
        0
    }
}

fn continue_width(source: &[u8], pos: usize) -> usize {
    let byte = source[pos];
    if byte < 0x80 {
        return usize::from(is_name_continue(byte));
    }
    let Some((code, width)) = decode(source, pos) else {
        return 0;
    };
    if in_ranges(xid_continue(code), code) {
        width
    } else {
        0
    }
}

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

fn conversion_scalar(code: u32, first: u8) -> u8 {
    if matches!(
        code,
        0xAA | 0x1D43
            | 0x2090
            | 0xFF41
            | 0x1_D41A
            | 0x1_D44E
            | 0x1_D482
            | 0x1_D4B6
            | 0x1_D4EA
            | 0x1_D51E
            | 0x1_D552
            | 0x1_D586
            | 0x1_D5BA
            | 0x1_D5EE
            | 0x1_D622
            | 0x1_D656
            | 0x1_D68A
    ) {
        return b'a';
    }
    if matches!(
        code,
        0x2B3
            | 0x1D63
            | 0xFF52
            | 0x1_D42B
            | 0x1_D45F
            | 0x1_D493
            | 0x1_D4C7
            | 0x1_D4FB
            | 0x1_D52F
            | 0x1_D563
            | 0x1_D597
            | 0x1_D5CB
            | 0x1_D5FF
            | 0x1_D633
            | 0x1_D667
            | 0x1_D69B
    ) {
        return b'r';
    }
    if matches!(
        code,
        0x17F
            | 0x2E2
            | 0x209B
            | 0xFF53
            | 0x1_D42C
            | 0x1_D460
            | 0x1_D494
            | 0x1_D4C8
            | 0x1_D4FC
            | 0x1_D530
            | 0x1_D564
            | 0x1_D598
            | 0x1_D5CC
            | 0x1_D600
            | 0x1_D634
            | 0x1_D668
            | 0x1_D69C
    ) {
        return b's';
    }
    first
}

pub(crate) fn conversion_letter(source: &[u8], start: usize) -> (u8, usize) {
    let first = byte_at(source, start);
    if first < 0x80 {
        return (first, 1);
    }
    match decode(source, start) {
        Some((code, width)) => (conversion_scalar(code, first), width),
        None => (first, 1),
    }
}

pub(crate) fn decode(source: &[u8], pos: usize) -> Option<(u32, usize)> {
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

#[cfg(test)]
mod tests {
    use super::{continuation_class, decode, in_ranges, scan_name};
    use crate::lexer::cursor::is_name_continue;

    #[test]
    fn continuation_class_covers_every_byte() {
        for byte in 0..=u8::MAX {
            let expected = if byte < 128 {
                u8::from(is_name_continue(byte))
            } else {
                2
            };
            assert_eq!(continuation_class(byte), expected, "{byte}");
        }
    }

    #[test]
    fn scan_name_stops_at_the_first_other_character() {
        assert_eq!(scan_name(b"ab_1 = 2", 0), 4);
        assert_eq!(scan_name("aé_1𝑥Z!".as_bytes(), 0), 10);
        assert_eq!(scan_name("aé€".as_bytes(), 0), 3);
        assert_eq!(scan_name("a\u{a0}".as_bytes(), 0), 1);
        assert_eq!(scan_name(b"a\xc3", 0), 1);
    }

    #[test]
    fn scan_name_stops_at_the_end_of_input() {
        assert_eq!(scan_name(b"abc", 1), 3);
        assert_eq!(scan_name("aé".as_bytes(), 1), 3);
    }

    #[test]
    fn decode_reads_one_code_point_of_each_width() {
        assert_eq!(decode("é".as_bytes(), 0), Some((0xE9, 2)));
        assert_eq!(decode("€".as_bytes(), 0), Some((0x20AC, 3)));
        assert_eq!(decode("𝑥".as_bytes(), 0), Some((0x1_D465, 4)));
        assert_eq!(decode("\u{10ffff}".as_bytes(), 0), Some((0x10_FFFF, 4)));
    }

    #[test]
    fn decode_refuses_overlong_surrogate_and_out_of_range_forms() {
        assert_eq!(decode(b"\xc1\xbf", 0), None);
        assert_eq!(decode(b"\xe0\x9f\xbf", 0), None);
        assert_eq!(decode(b"\xed\xa0\x80", 0), None);
        assert_eq!(decode(b"\xf0\x8f\xbf\xbf", 0), None);
        assert_eq!(decode(b"\xf4\x90\x80\x80", 0), None);
        assert_eq!(decode(b"\xbf", 0), None);
        assert_eq!(decode(b"\xe2\x82", 0), None);
    }

    #[test]
    fn in_ranges_finds_the_bounds_and_nothing_between() {
        let ranges = [(2, 4), (8, 8), (10, 20)];
        for code in [2, 3, 4, 8, 10, 15, 20] {
            assert!(in_ranges(&ranges, code), "{code}");
        }
        for code in [0, 1, 5, 7, 9, 21, u32::MAX] {
            assert!(!in_ranges(&ranges, code), "{code}");
        }
        assert!(!in_ranges(&[], 0));
    }
}
