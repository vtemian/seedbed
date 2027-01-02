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

#[expect(
    clippy::inline_always,
    reason = "keep the ASCII continuation loop in both lexer specializations"
)]
#[inline(always)]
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

#[expect(
    clippy::too_many_lines,
    reason = "one arm per normalized constant letter"
)]
fn constant_scalar(code: u32, first: u8) -> u8 {
    if matches!(
        code,
        0x1D3A
            | 0x2115
            | 0xFF2E
            | 0x1_D40D
            | 0x1_D441
            | 0x1_D475
            | 0x1_D4A9
            | 0x1_D4DD
            | 0x1_D511
            | 0x1_D579
            | 0x1_D5AD
            | 0x1_D5E1
            | 0x1_D615
            | 0x1_D649
            | 0x1_D67D
    ) {
        return b'N';
    }
    if matches!(
        code,
        0xBA | 0x1D52
            | 0x2092
            | 0x2134
            | 0xFF4F
            | 0x1_D428
            | 0x1_D45C
            | 0x1_D490
            | 0x1_D4F8
            | 0x1_D52C
            | 0x1_D560
            | 0x1_D594
            | 0x1_D5C8
            | 0x1_D5FC
            | 0x1_D630
            | 0x1_D664
            | 0x1_D698
    ) {
        return b'o';
    }
    if matches!(
        code,
        0x207F
            | 0x2099
            | 0xFF4E
            | 0x1_D427
            | 0x1_D45B
            | 0x1_D48F
            | 0x1_D4C3
            | 0x1_D4F7
            | 0x1_D52B
            | 0x1_D55F
            | 0x1_D593
            | 0x1_D5C7
            | 0x1_D5FB
            | 0x1_D62F
            | 0x1_D663
            | 0x1_D697
    ) {
        return b'n';
    }
    if matches!(
        code,
        0x1D49
            | 0x2091
            | 0x212F
            | 0x2147
            | 0xFF45
            | 0x1_D41E
            | 0x1_D452
            | 0x1_D486
            | 0x1_D4EE
            | 0x1_D522
            | 0x1_D556
            | 0x1_D58A
            | 0x1_D5BE
            | 0x1_D5F2
            | 0x1_D626
            | 0x1_D65A
            | 0x1_D68E
    ) {
        return b'e';
    }
    if matches!(
        code,
        0x1D40
            | 0xFF34
            | 0x1_D413
            | 0x1_D447
            | 0x1_D47B
            | 0x1_D4AF
            | 0x1_D4E3
            | 0x1_D517
            | 0x1_D54B
            | 0x1_D57F
            | 0x1_D5B3
            | 0x1_D5E7
            | 0x1_D61B
            | 0x1_D64F
            | 0x1_D683
    ) {
        return b'T';
    }
    if matches!(
        code,
        0x1D58
            | 0x1D64
            | 0xFF55
            | 0x1_D42E
            | 0x1_D462
            | 0x1_D496
            | 0x1_D4CA
            | 0x1_D4FE
            | 0x1_D532
            | 0x1_D566
            | 0x1_D59A
            | 0x1_D5CE
            | 0x1_D602
            | 0x1_D636
            | 0x1_D66A
            | 0x1_D69E
    ) {
        return b'u';
    }
    if matches!(
        code,
        0x2131
            | 0xA7F3
            | 0xFF26
            | 0x1_D405
            | 0x1_D439
            | 0x1_D46D
            | 0x1_D4D5
            | 0x1_D509
            | 0x1_D53D
            | 0x1_D571
            | 0x1_D5A5
            | 0x1_D5D9
            | 0x1_D60D
            | 0x1_D641
            | 0x1_D675
    ) {
        return b'F';
    }
    if matches!(
        code,
        0x2E1
            | 0x2097
            | 0x2113
            | 0x217C
            | 0xFF4C
            | 0x1_D425
            | 0x1_D459
            | 0x1_D48D
            | 0x1_D4C1
            | 0x1_D4F5
            | 0x1_D529
            | 0x1_D55D
            | 0x1_D591
            | 0x1_D5C5
            | 0x1_D5F9
            | 0x1_D62D
            | 0x1_D661
            | 0x1_D695
    ) {
        return b'l';
    }
    conversion_scalar(code, first)
}

pub(crate) fn constant_letter(source: &[u8], start: usize) -> (u8, usize) {
    let first = byte_at(source, start);
    if first < 0x80 {
        return (first, 1);
    }
    match decode(source, start) {
        Some((code, width)) => (constant_scalar(code, first), width),
        None => (first, 1),
    }
}

fn constant_word(source: &[u8], start: usize, end: usize, word: &[u8]) -> bool {
    if start >= end || end - start <= word.len() {
        return false;
    }
    let mut index = 0;
    let mut pos = start;
    while index < word.len() {
        let letter = constant_letter(source, pos);
        if letter.0 != word[index] || pos >= end || letter.1 > end - pos {
            return false;
        }
        pos += letter.1;
        index += 1;
    }
    pos == end
}

pub(crate) fn constant_name(source: &[u8], start: usize, end: usize) -> bool {
    constant_word(source, start, end, b"None")
        || constant_word(source, start, end, b"True")
        || constant_word(source, start, end, b"False")
}

#[expect(
    clippy::cognitive_complexity,
    clippy::too_many_lines,
    reason = "one arm per normalized future letter"
)]
fn future_scalar(code: u32, first: u8) -> u8 {
    if matches!(
        code,
        0x1D38
            | 0x2112
            | 0x216C
            | 0xFF2C
            | 0x1_D40B
            | 0x1_D43F
            | 0x1_D473
            | 0x1_D4DB
            | 0x1_D50F
            | 0x1_D543
            | 0x1_D577
            | 0x1_D5AB
            | 0x1_D5DF
            | 0x1_D613
            | 0x1_D647
            | 0x1_D67B
    ) {
        return b'L';
    }
    if matches!(
        code,
        0x1D41
            | 0xFF35
            | 0x1_D414
            | 0x1_D448
            | 0x1_D47C
            | 0x1_D4B0
            | 0x1_D4E4
            | 0x1_D518
            | 0x1_D54C
            | 0x1_D580
            | 0x1_D5B4
            | 0x1_D5E8
            | 0x1_D61C
            | 0x1_D650
            | 0x1_D684
    ) {
        return b'U';
    }
    if matches!(code, 0xFE33 | 0xFE34 | 0xFE4D | 0xFE4E | 0xFE4F | 0xFF3F) {
        return b'_';
    }
    if matches!(
        code,
        0x1D47
            | 0xFF42
            | 0x1_D41B
            | 0x1_D44F
            | 0x1_D483
            | 0x1_D4B7
            | 0x1_D4EB
            | 0x1_D51F
            | 0x1_D553
            | 0x1_D587
            | 0x1_D5BB
            | 0x1_D5EF
            | 0x1_D623
            | 0x1_D657
            | 0x1_D68B
    ) {
        return b'b';
    }
    if matches!(
        code,
        0x1D9C
            | 0x217D
            | 0xFF43
            | 0x1_D41C
            | 0x1_D450
            | 0x1_D484
            | 0x1_D4B8
            | 0x1_D4EC
            | 0x1_D520
            | 0x1_D554
            | 0x1_D588
            | 0x1_D5BC
            | 0x1_D5F0
            | 0x1_D624
            | 0x1_D658
            | 0x1_D68C
    ) {
        return b'c';
    }
    if matches!(
        code,
        0x1D48
            | 0x2146
            | 0x217E
            | 0xFF44
            | 0x1_D41D
            | 0x1_D451
            | 0x1_D485
            | 0x1_D4B9
            | 0x1_D4ED
            | 0x1_D521
            | 0x1_D555
            | 0x1_D589
            | 0x1_D5BD
            | 0x1_D5F1
            | 0x1_D625
            | 0x1_D659
            | 0x1_D68D
    ) {
        return b'd';
    }
    if matches!(
        code,
        0x1DA0
            | 0xFF46
            | 0x1_D41F
            | 0x1_D453
            | 0x1_D487
            | 0x1_D4BB
            | 0x1_D4EF
            | 0x1_D523
            | 0x1_D557
            | 0x1_D58B
            | 0x1_D5BF
            | 0x1_D5F3
            | 0x1_D627
            | 0x1_D65B
            | 0x1_D68F
    ) {
        return b'f';
    }
    if matches!(
        code,
        0x1D4D
            | 0x210A
            | 0xFF47
            | 0x1_D420
            | 0x1_D454
            | 0x1_D488
            | 0x1_D4F0
            | 0x1_D524
            | 0x1_D558
            | 0x1_D58C
            | 0x1_D5C0
            | 0x1_D5F4
            | 0x1_D628
            | 0x1_D65C
            | 0x1_D690
    ) {
        return b'g';
    }
    if matches!(
        code,
        0x2B0
            | 0x2095
            | 0x210E
            | 0xFF48
            | 0x1_D421
            | 0x1_D489
            | 0x1_D4BD
            | 0x1_D4F1
            | 0x1_D525
            | 0x1_D559
            | 0x1_D58D
            | 0x1_D5C1
            | 0x1_D5F5
            | 0x1_D629
            | 0x1_D65D
            | 0x1_D691
    ) {
        return b'h';
    }
    if matches!(
        code,
        0x1D62
            | 0x2071
            | 0x2139
            | 0x2148
            | 0x2170
            | 0xFF49
            | 0x1_D422
            | 0x1_D456
            | 0x1_D48A
            | 0x1_D4BE
            | 0x1_D4F2
            | 0x1_D526
            | 0x1_D55A
            | 0x1_D58E
            | 0x1_D5C2
            | 0x1_D5F6
            | 0x1_D62A
            | 0x1_D65E
            | 0x1_D692
    ) {
        return b'i';
    }
    if matches!(
        code,
        0x1D50
            | 0x2098
            | 0x217F
            | 0xFF4D
            | 0x1_D426
            | 0x1_D45A
            | 0x1_D48E
            | 0x1_D4C2
            | 0x1_D4F6
            | 0x1_D52A
            | 0x1_D55E
            | 0x1_D592
            | 0x1_D5C6
            | 0x1_D5FA
            | 0x1_D62E
            | 0x1_D662
            | 0x1_D696
    ) {
        return b'm';
    }
    if matches!(
        code,
        0x1D56
            | 0x209A
            | 0xFF50
            | 0x1_D429
            | 0x1_D45D
            | 0x1_D491
            | 0x1_D4C5
            | 0x1_D4F9
            | 0x1_D52D
            | 0x1_D561
            | 0x1_D595
            | 0x1_D5C9
            | 0x1_D5FD
            | 0x1_D631
            | 0x1_D665
            | 0x1_D699
    ) {
        return b'p';
    }
    if matches!(
        code,
        0x1D57
            | 0x209C
            | 0xFF54
            | 0x1_D42D
            | 0x1_D461
            | 0x1_D495
            | 0x1_D4C9
            | 0x1_D4FD
            | 0x1_D531
            | 0x1_D565
            | 0x1_D599
            | 0x1_D5CD
            | 0x1_D601
            | 0x1_D635
            | 0x1_D669
            | 0x1_D69D
    ) {
        return b't';
    }
    if matches!(
        code,
        0x1D5B
            | 0x1D65
            | 0x2174
            | 0xFF56
            | 0x1_D42F
            | 0x1_D463
            | 0x1_D497
            | 0x1_D4CB
            | 0x1_D4FF
            | 0x1_D533
            | 0x1_D567
            | 0x1_D59B
            | 0x1_D5CF
            | 0x1_D603
            | 0x1_D637
            | 0x1_D66B
            | 0x1_D69F
    ) {
        return b'v';
    }
    if matches!(
        code,
        0x2B7
            | 0xFF57
            | 0x1_D430
            | 0x1_D464
            | 0x1_D498
            | 0x1_D4CC
            | 0x1_D500
            | 0x1_D534
            | 0x1_D568
            | 0x1_D59C
            | 0x1_D5D0
            | 0x1_D604
            | 0x1_D638
            | 0x1_D66C
            | 0x1_D6A0
    ) {
        return b'w';
    }
    if matches!(
        code,
        0x2B8
            | 0xFF59
            | 0x1_D432
            | 0x1_D466
            | 0x1_D49A
            | 0x1_D4CE
            | 0x1_D502
            | 0x1_D536
            | 0x1_D56A
            | 0x1_D59E
            | 0x1_D5D2
            | 0x1_D606
            | 0x1_D63A
            | 0x1_D66E
            | 0x1_D6A2
    ) {
        return b'y';
    }
    constant_scalar(code, first)
}

fn future_pair(code: u32, first: u8, width: usize) -> (u8, usize, u8) {
    if matches!(code, 0x2173) {
        return (b'i', width, b'v');
    }
    if matches!(code, 0x2175) {
        return (b'v', width, b'i');
    }
    if matches!(code, 0xFB05 | 0xFB06) {
        return (b's', width, b't');
    }
    (future_scalar(code, first), width, 0)
}

pub(crate) fn future_letter(source: &[u8], start: usize) -> (u8, usize, u8) {
    let first = byte_at(source, start);
    if first < 0x80 {
        return (first, 1, 0);
    }
    match decode(source, start) {
        Some((code, width)) => future_pair(code, first, width),
        None => (first, 1, 0),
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
