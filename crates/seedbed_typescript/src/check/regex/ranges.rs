use super::context::{Context, source_point, wide};
use super::escape::character_escape;
use super::log::{Fault, Log, missing, note};
use super::property::class_escape;
use super::view::{BEYOND, View, ahead, code, size};

struct Atom {
    character: Option<u32>,
    next: usize,
}

fn known(value: u32, next: usize) -> Atom {
    Atom {
        character: Some(value),
        next,
    }
}

fn class_atom(ctx: &Context, pos: usize, log: &mut Log) -> Atom {
    let v = &ctx.input;
    if code(v, pos) != 92 {
        let found = source_point(ctx, pos);
        return known(found.value, found.next);
    }
    if pos + 1 >= size(v) {
        note(log, v, Fault::UnexpectedEnd, pos, pos + 1);
        return known(92, pos + 1);
    }
    if ahead(v, pos, 1) == 45 {
        return known(45, pos + 2);
    }
    if let Some(found) = class_escape(ctx, pos, log) {
        return Atom {
            character: None,
            next: found.next,
        };
    }
    let found = character_escape(ctx, pos, false, log);
    known(found.value, found.next)
}

fn class_exit(v: &View, pos: usize) -> bool {
    pos >= size(v) || code(v, pos) == 93
}

fn endpoint(ctx: &Context, pos: usize, atom: &Atom, log: &mut Log) {
    if wide(ctx.mode) && atom.character.is_none() {
        note(log, &ctx.input, Fault::Endpoint, pos, atom.next);
    }
}

pub(super) fn reversed(low: Option<u32>, high: Option<u32>) -> bool {
    if let Some(a) = low
        && let Some(b) = high
    {
        return a < BEYOND && b < a;
    }
    false
}

fn range_item(ctx: &Context, pos: usize, log: &mut Log) -> usize {
    let v = &ctx.input;
    let low = class_atom(ctx, pos, log);
    if code(v, low.next) != 45 {
        return low.next;
    }
    let second = low.next + 1;
    if class_exit(v, second) {
        return second;
    }
    endpoint(ctx, pos, &low, log);
    let high = class_atom(ctx, second, log);
    endpoint(ctx, second, &high, log);
    if reversed(low.character, high.character) {
        note(log, v, Fault::ReversedRange, pos, high.next);
    }
    high.next
}

pub(super) fn class_ranges(ctx: &Context, start: usize, log: &mut Log) -> usize {
    let v = &ctx.input;
    let mut pos = if ahead(v, start, 1) == 94 {
        start + 2
    } else {
        start + 1
    };
    while pos < size(v) {
        if code(v, pos) == 93 {
            return pos + 1;
        }
        let next = range_item(ctx, pos, log);
        pos = if next > pos { next } else { pos + 1 };
    }
    missing(log, v, pos);
    pos
}
