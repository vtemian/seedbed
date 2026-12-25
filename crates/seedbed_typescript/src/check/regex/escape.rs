use super::context::{Context, digit, wide};
use super::hex::hex_escape;
use super::log::{Fault, Log, note};
use super::view::{Point, View, ahead};

fn octal_digit(code: u32) -> bool {
    matches!(code, 48..=55)
}

fn octal(v: &View, pos: usize, atom: bool, log: &mut Log) -> Point {
    let first = ahead(v, pos, 1);
    let second = ahead(v, pos, 2);
    let third = ahead(v, pos, 3);
    if first == 48 && !digit(second) {
        return Point {
            value: 0,
            next: pos + 2,
        };
    }
    let mut value = first - 48;
    let mut next = pos + 2;
    if octal_digit(second) {
        value = value * 8 + (second - 48);
        next += 1;
        if first <= 51 && octal_digit(third) {
            value = value * 8 + (third - 48);
            next += 1;
        }
    }
    let fault = if atom || first == 48 {
        Fault::OctalEscape
    } else {
        Fault::ClassOctal
    };
    note(log, v, fault, pos, next);
    Point { value, next }
}

fn control(ctx: &Context, pos: usize, atom: bool, log: &mut Log) -> Point {
    let found = ahead(&ctx.input, pos, 2);
    if matches!(found, 65..=90 | 97..=122) {
        return Point {
            value: found % 32,
            next: pos + 3,
        };
    }
    if wide(ctx.mode) {
        note(log, &ctx.input, Fault::ControlEscape, pos, pos + 2);
    } else if atom {
        return Point {
            value: 92,
            next: pos + 1,
        };
    }
    Point {
        value: found,
        next: pos + 2,
    }
}

fn escaped_literal(code: u32) -> Option<u32> {
    match code {
        98 => Some(8),
        116 => Some(9),
        110 => Some(10),
        118 => Some(11),
        102 => Some(12),
        114 => Some(13),
        34 | 36 | 39..=43 | 46 | 47 | 63 | 91..=94 | 123..=125 => Some(code),
        _ => None,
    }
}

fn plain(ctx: &Context, pos: usize, code: u32, log: &mut Log) -> Point {
    let next = pos + 2;
    if matches!(code, 56 | 57) {
        note(log, &ctx.input, Fault::ClassDecimal, pos, next);
        return Point { value: code, next };
    }
    if let Some(value) = escaped_literal(code) {
        return Point { value, next };
    }
    if wide(ctx.mode) {
        note(log, &ctx.input, Fault::IdentityEscape, pos, next);
    }
    Point { value: code, next }
}

pub(super) fn character_escape(ctx: &Context, pos: usize, atom: bool, log: &mut Log) -> Point {
    let found = ahead(&ctx.input, pos, 1);
    match found {
        99 => control(ctx, pos, atom, log),
        117 | 120 => hex_escape(ctx, pos, log),
        48..=55 => octal(&ctx.input, pos, atom, log),
        _ => plain(ctx, pos, found, log),
    }
}
