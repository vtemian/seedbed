use crate::scanner::digits::Radix;
use crate::scanner::number::scan_numeric_literal;
use crate::text::Span;
use alloc::vec::Vec;
use big::{Big, doubled, less, scaled, small, tens};
use render::render;
use rounding::{Rounded, rounded};

pub(crate) mod big;
mod render;
pub(crate) mod rounding;

const KEPT: i128 = 1100;

fn digit(byte: u8) -> i128 {
    match byte {
        b'1' => 1,
        b'2' => 2,
        b'3' => 3,
        b'4' => 4,
        b'5' => 5,
        b'6' => 6,
        b'7' => 7,
        b'8' => 8,
        b'9' => 9,
        b'a' | b'A' => 10,
        b'b' | b'B' => 11,
        b'c' | b'C' => 12,
        b'd' | b'D' => 13,
        b'e' | b'E' => 14,
        b'f' | b'F' => 15,
        _ => 0,
    }
}

fn base(radix: Radix) -> i128 {
    match radix {
        Radix::Binary => 2,
        Radix::Octal => 8,
        Radix::Decimal => 10,
        Radix::Hex => 16,
    }
}

fn integer(src: &[u8], span: Span, base: i128) -> Big {
    let limit = doubled(small(1), 1024);
    let mut value = small(0);
    let mut i = span.start;
    while i < span.stop {
        if src[i] != b'_' {
            value = scaled(&value, base, digit(src[i]));
            if less(&limit, &value) {
                value = scaled(&limit, 1, 0);
            }
        }
        i += 1;
    }
    value
}

struct Body {
    value: Big,
    count: i128,
    fraction: i128,
    dropped: bool,
    pointed: bool,
}

fn empty() -> Body {
    Body {
        value: small(0),
        count: 0,
        fraction: 0,
        dropped: false,
        pointed: false,
    }
}

fn digit_step(body: Body, byte: u8) -> Body {
    let mut body = body;
    if body.pointed {
        body.fraction += 1;
    }
    if body.count == 0 && byte == b'0' {
        return body;
    }
    body.count += 1;
    if body.count <= KEPT {
        body.value = scaled(&body.value, 10, digit(byte));
    } else if byte != b'0' {
        body.dropped = true;
    }
    body
}

fn body_step(body: Body, byte: u8) -> Body {
    let mut body = body;
    if byte == b'_' {
        return body;
    }
    if byte == b'.' && !body.pointed {
        body.pointed = true;
        return body;
    }
    digit_step(body, byte)
}

fn exponent_mark(byte: u8) -> bool {
    byte == b'e' || byte == b'E'
}

fn body(src: &[u8], span: Span) -> (Body, usize) {
    let mut body = empty();
    let mut i = span.start;
    while i < span.stop {
        if exponent_mark(src[i]) {
            return (body, i + 1);
        }
        body = body_step(body, src[i]);
        i += 1;
    }
    (body, i)
}

fn written(src: &[u8], span: Span) -> i128 {
    let mut count = 0;
    let mut i = span.start;
    while i < span.stop {
        if src[i] != b'_' {
            count += 1;
        }
        i += 1;
    }
    count
}

fn magnitude(src: &[u8], span: Span, bound: i128) -> i128 {
    let mut value = 0;
    let mut i = span.start;
    while i < span.stop {
        if src[i] != b'_' {
            value = value * 10 + digit(src[i]);
            if value > bound {
                value = bound;
            }
        }
        i += 1;
    }
    value
}

fn first_digit(src: &[u8], span: Span) -> usize {
    let mut i = span.start;
    while i < span.stop && src[i] == b'_' {
        i += 1;
    }
    i
}

fn exponent(src: &[u8], span: Span, bound: i128) -> i128 {
    let span = Span {
        start: first_digit(src, span),
        stop: span.stop,
    };
    if span.start < span.stop {
        let digits = Span {
            start: span.start + 1,
            stop: span.stop,
        };
        if src[span.start] == b'-' {
            return -magnitude(src, digits, bound);
        }
        if src[span.start] == b'+' {
            return magnitude(src, digits, bound);
        }
    }
    magnitude(src, span, bound)
}

fn decimal(src: &[u8], span: Span) -> Rounded {
    let (body, start) = body(src, span);
    let rest = Span {
        start,
        stop: span.stop,
    };
    let power = exponent(src, rest, written(src, span) + 400) - body.fraction;
    let position = power + body.count;
    if body.count == 0 || position < -323 {
        return Rounded::Zero;
    }
    if position > 309 {
        return Rounded::Infinite;
    }
    if body.dropped {
        let scale = position - KEPT - 1;
        return rounded(
            tens(scaled(&body.value, 10, 1), scale),
            tens(small(1), -scale),
        );
    }
    let kept = if body.count < KEPT { body.count } else { KEPT };
    let scale = position - kept;
    rounded(tens(body.value, scale), tens(small(1), -scale))
}

fn text(out: Vec<u8>, number: &Rounded) -> Vec<u8> {
    let mut out = out;
    match number {
        Rounded::Zero => {
            out.push(b'0');
            out
        }
        Rounded::Infinite => {
            out.extend_from_slice(b"Infinity");
            out
        }
        Rounded::Finite(decimal) => render(out, decimal),
    }
}

pub(super) fn number_key(src: &[u8], span: Span, negative: bool) -> Option<Vec<u8>> {
    let Ok(Some(info)) = scan_numeric_literal(src, span.start) else {
        return None;
    };
    if info.stop != span.stop || info.bigint {
        return None;
    }
    let mut out = Vec::new();
    if negative {
        out.push(b'-');
    }
    if matches!(info.radix, Radix::Decimal) {
        return Some(text(out, &decimal(src, span)));
    }
    let digits = Span {
        start: span.start + 2,
        stop: span.stop,
    };
    let value = integer(src, digits, base(info.radix));
    Some(text(out, &rounded(value, small(1))))
}

#[cfg(test)]
mod tests {
    use super::number_key;
    use crate::text::Span;
    use alloc::string::String;

    fn key(text: &str) -> String {
        let span = Span {
            start: 0,
            stop: text.len(),
        };
        String::from_utf8(number_key(text.as_bytes(), span, false).unwrap()).unwrap()
    }

    #[test]
    fn numbers_keep_their_shortest_decimal_name() {
        for (text, expected) in [
            ("0", "0"),
            ("0.0", "0"),
            ("1", "1"),
            ("1_000", "1000"),
            ("1.50", "1.5"),
            ("0x1F", "31"),
            ("0b101", "5"),
            ("1e21", "1e+21"),
            ("1e20", "100000000000000000000"),
            ("0.000001", "0.000001"),
            ("0.0000001", "1e-7"),
            ("123e-9", "1.23e-7"),
            ("9007199254740993", "9007199254740992"),
            ("5e-324", "5e-324"),
            ("2e-324", "0"),
            ("1.7976931348623157e308", "1.7976931348623157e+308"),
            ("1e309", "Infinity"),
            ("0.1e1", "1"),
        ] {
            assert_eq!(key(text), expected);
        }
    }
}
