use super::context::{Context, Found, digit, expect, wide};
use super::log::{Fault, Log, note};
use super::view::{View, code};
use crate::check::number_key::big::{Big, doubled, less, scaled, small};
use crate::check::number_key::rounding::units;

fn digit_value(code: u32) -> i128 {
    match code {
        49 => 1,
        50 => 2,
        51 => 3,
        52 => 4,
        53 => 5,
        54 => 6,
        55 => 7,
        56 => 8,
        57 => 9,
        _ => 0,
    }
}

fn count_value(v: &View, start: usize, stop: usize) -> Big {
    let limit = doubled(small(1), 1024);
    let mut value = small(0);
    let mut pos = start;
    while pos < stop {
        value = scaled(&value, 10, digit_value(code(v, pos)));
        if less(&limit, &value) {
            value = scaled(&limit, 1, 0);
        }
        pos += 1;
    }
    value
}

fn descending(v: &View, counts: Counts) -> bool {
    let low = count_value(v, counts.start, counts.lower);
    let high = count_value(v, counts.lower + 1, counts.stop);
    if !less(&high, &low) {
        return false;
    }
    less(&units(high, small(1)), &units(low, small(1)))
}

pub(super) fn digits_end(v: &View, start: usize) -> usize {
    let mut pos = start;
    while digit(code(v, pos)) {
        pos += 1;
    }
    pos
}

fn finish(v: &View, pos: usize, stop: usize, available: bool, log: &mut Log) -> Found {
    let next = if code(v, stop) == 63 { stop + 1 } else { stop };
    if !available {
        note(log, v, Fault::Repetition, pos, next);
    }
    Found { value: false, next }
}

#[derive(Clone, Copy)]
struct Counts {
    start: usize,
    lower: usize,
    stop: usize,
    upper: bool,
}

fn vague(v: &View, counts: Counts, closed: bool) -> bool {
    counts.lower == counts.start && !(code(v, counts.lower) == 44 && (counts.upper || closed))
}

fn literal(ctx: &Context, complete: bool) -> bool {
    !complete && !wide(ctx.mode)
}

fn order(v: &View, counts: Counts, log: &mut Log) {
    if counts.lower == counts.start {
        note(log, v, Fault::CountMinimum, counts.start, counts.start);
    } else if counts.upper && descending(v, counts) {
        note(log, v, Fault::CountOrder, counts.start, counts.stop);
    }
}

fn read_counts(v: &View, start: usize, lower: usize) -> Counts {
    if code(v, lower) == 44 {
        let stop = digits_end(v, lower + 1);
        return Counts {
            start,
            lower,
            stop,
            upper: stop > lower + 1,
        };
    }
    Counts {
        start,
        lower,
        stop: lower,
        upper: false,
    }
}

fn bounds(ctx: &Context, pos: usize, available: bool, log: &mut Log) -> Found {
    let v = &ctx.input;
    let start = pos + 1;
    let lower = digits_end(v, start);
    if literal(ctx, lower != start) {
        return Found {
            value: true,
            next: start,
        };
    }
    let counts = read_counts(v, start, lower);
    let closed = code(v, counts.stop) == 125;
    if vague(v, counts, closed) {
        note(log, v, Fault::Unexpected, pos, start);
        return Found {
            value: true,
            next: counts.stop,
        };
    }
    if literal(ctx, closed) {
        return Found {
            value: true,
            next: counts.stop,
        };
    }
    order(v, counts, log);
    let next = expect(v, 125, counts.stop, log);
    finish(v, pos, next, available, log)
}

pub(super) fn quantifier(ctx: &Context, pos: usize, available: bool, log: &mut Log) -> Found {
    if code(&ctx.input, pos) != 123 {
        return finish(&ctx.input, pos, pos + 1, available, log);
    }
    bounds(ctx, pos, available, log)
}
