use super::context::{Context, wide};
use super::log::{Fault, Log, note};
use super::view::{BEYOND, Point, View, ahead, code, size};

fn hex_digit(code: u32) -> Option<u32> {
    match code {
        48..=57 => Some(code - 48),
        65..=70 => Some(code - 55),
        97..=102 => Some(code - 87),
        _ => None,
    }
}

pub(super) fn hex_run(v: &View, start: usize, count: usize) -> Point {
    let mut value = 0;
    let mut pos = start;
    let mut left = count;
    while left > 0
        && let Some(digit) = hex_digit(code(v, pos))
    {
        value = value * 16 + digit;
        if value > BEYOND {
            value = BEYOND;
        }
        pos += 1;
        left -= 1;
    }
    Point { value, next: pos }
}

pub(super) fn rest(v: &View, pos: usize) -> usize {
    if pos < size(v) {
        return size(v) - pos;
    }
    0
}

pub(super) fn unclosed(v: &View, pos: usize) -> Fault {
    if pos >= size(v) {
        return Fault::UnexpectedEnd;
    }
    Fault::EscapeBrace
}

fn digits_fault(start: usize, run: &Point) -> Option<Fault> {
    if run.next == start {
        return Some(Fault::HexDigitExpected);
    }
    if run.value == BEYOND {
        return Some(Fault::EscapeScalar);
    }
    None
}

fn braced(ctx: &Context, pos: usize, log: &mut Log) -> Point {
    let v = &ctx.input;
    let start = pos + 3;
    let run = hex_run(v, start, rest(v, start));
    let digits = digits_fault(start, &run);
    if let Some(found) = digits {
        note(log, v, found, start, run.next);
    }
    let closed = code(v, run.next) == 125;
    let next = if closed { run.next + 1 } else { run.next };
    if !closed {
        note(log, v, unclosed(v, run.next), run.next, run.next);
    }
    if !wide(ctx.mode) {
        note(log, v, Fault::LegacyUnicode, pos, next);
    }
    if closed && digits.is_none() {
        return Point {
            value: run.value,
            next,
        };
    }
    Point {
        value: BEYOND,
        next,
    }
}

fn paired(v: &View, high: &Point) -> Option<Point> {
    if !matches!(high.value, 0xD800..=0xDBFF)
        || rest(v, high.next) <= 6
        || code(v, high.next) != 92
        || ahead(v, high.next, 1) != 117
    {
        return None;
    }
    let low = hex_run(v, high.next + 2, 4);
    if low.next != high.next + 6 || !matches!(low.value, 0xDC00..=0xDFFF) {
        return None;
    }
    Some(Point {
        value: 0x1_0000 + (high.value - 0xD800) * 1024 + (low.value - 0xDC00),
        next: low.next,
    })
}

fn fixed(ctx: &Context, pos: usize, count: usize, log: &mut Log) -> Point {
    let v = &ctx.input;
    let start = pos + 2;
    let run = hex_run(v, start, count);
    if run.next - start != count {
        note(log, v, Fault::HexDigitExpected, run.next, run.next);
        return Point {
            value: BEYOND,
            next: run.next,
        };
    }
    if wide(ctx.mode)
        && let Some(found) = paired(v, &run)
    {
        return found;
    }
    run
}

pub(super) fn hex_escape(ctx: &Context, pos: usize, log: &mut Log) -> Point {
    if ahead(&ctx.input, pos, 1) == 120 {
        return fixed(ctx, pos, 2, log);
    }
    if ahead(&ctx.input, pos, 2) == 123 {
        return braced(ctx, pos, log);
    }
    fixed(ctx, pos, 4, log)
}
