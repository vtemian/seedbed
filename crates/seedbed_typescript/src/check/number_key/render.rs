use super::rounding::Decimal;
use alloc::vec::Vec;

fn digit(value: i128) -> u8 {
    match value {
        0 => b'0',
        1 => b'1',
        2 => b'2',
        3 => b'3',
        4 => b'4',
        5 => b'5',
        6 => b'6',
        7 => b'7',
        8 => b'8',
        _ => b'9',
    }
}

struct Digits {
    reversed: Vec<u8>,
    count: i128,
}

fn digits(n: i128) -> Digits {
    let mut reversed = Vec::new();
    let mut count = 1;
    let mut n = n;
    while n >= 10 {
        reversed.push(digit(n % 10));
        n /= 10;
        count += 1;
    }
    reversed.push(digit(n));
    Digits { reversed, count }
}

fn trailing(reversed: &[u8]) -> usize {
    let mut i = 0;
    while i < reversed.len() && reversed[i] == b'0' {
        i += 1;
    }
    i
}

fn pointed(out: Vec<u8>, reversed: &[u8], low: usize, point: i128) -> (Vec<u8>, i128) {
    let mut out = out;
    let mut left = point;
    let mut i = reversed.len();
    while i > low {
        if left == 0 {
            out.push(b'.');
        }
        i -= 1;
        out.push(reversed[i]);
        left -= 1;
    }
    (out, left)
}

fn zeros(out: Vec<u8>, count: i128) -> Vec<u8> {
    let mut out = out;
    let mut left = count;
    while left > 0 {
        out.push(b'0');
        left -= 1;
    }
    out
}

fn exponent(out: Vec<u8>, power: i128) -> Vec<u8> {
    let mut out = out;
    out.push(b'e');
    let size = if power < 0 {
        out.push(b'-');
        -power
    } else {
        out.push(b'+');
        power
    };
    let written = digits(size);
    let (out, _) = pointed(out, &written.reversed, 0, -1);
    out
}

pub(super) fn render(out: Vec<u8>, number: &Decimal) -> Vec<u8> {
    let mut out = out;
    let written = digits(number.value);
    let point = number.scale + written.count;
    let low = trailing(&written.reversed);
    if 0 < point && point <= 21 {
        let (out, left) = pointed(out, &written.reversed, low, point);
        return zeros(out, left);
    }
    if -6 < point && point <= 0 {
        out.push(b'0');
        out.push(b'.');
        let (out, _) = pointed(zeros(out, -point), &written.reversed, low, -1);
        return out;
    }
    let (out, _) = pointed(out, &written.reversed, low, 1);
    exponent(out, point - 1)
}
