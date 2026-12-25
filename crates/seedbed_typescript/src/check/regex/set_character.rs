use super::context::{Context, Found, source_point};
use super::escape::character_escape;
use super::log::{Fault, Log, missing, note};
use super::view::{BEYOND, Point, ahead, code, size};

fn escaped_punctuation(code: u32) -> bool {
    matches!(code, 33 | 35 | 37 | 38 | 44 | 45 | 58..=62 | 64 | 96 | 126)
}

fn reserved_double(code: u32) -> bool {
    matches!(
        code,
        33 | 35 | 37 | 38 | 42..=44 | 46 | 58..=64 | 96 | 126
    )
}

fn syntax_character(code: u32) -> bool {
    matches!(code, 40 | 41 | 45 | 47 | 91 | 93 | 123..=125)
}

pub(super) fn set_character(ctx: &Context, pos: usize, log: &mut Log) -> Point {
    let v = &ctx.input;
    let found = code(v, pos);
    if found == BEYOND {
        return Point {
            value: BEYOND,
            next: pos,
        };
    }
    let later = ahead(v, pos, 1);
    if found == 92 {
        if escaped_punctuation(later) {
            return Point {
                value: later,
                next: pos + 2,
            };
        }
        return character_escape(ctx, pos, false, log);
    }
    if found == later && reserved_double(found) {
        note(log, v, Fault::DoublePunctuator, pos, pos + 2);
        return Point {
            value: BEYOND,
            next: pos + 2,
        };
    }
    if syntax_character(found) {
        note(log, v, Fault::Unexpected, pos, pos + 1);
        return Point {
            value: found,
            next: pos + 1,
        };
    }
    source_point(ctx, pos)
}

fn string_contents(ctx: &Context, start: usize, log: &mut Log) -> Found {
    let v = &ctx.input;
    let mut pos = start;
    let mut count: usize = 0;
    let mut strings = false;
    while pos < size(v) {
        let found = code(v, pos);
        if found == 125 {
            return Found {
                value: strings || count != 1,
                next: pos + 1,
            };
        }
        if found == 124 {
            strings = strings || count != 1;
            count = 0;
            pos += 1;
        } else {
            let next = set_character(ctx, pos, log).next;
            count += 1;
            pos = if next > pos { next } else { pos + 1 };
        }
    }
    missing(log, v, pos);
    Found {
        value: strings,
        next: pos,
    }
}

pub(super) fn string_disjunction(ctx: &Context, pos: usize, log: &mut Log) -> Found {
    if ahead(&ctx.input, pos, 2) == 123 {
        return string_contents(ctx, pos + 3, log);
    }
    note(log, &ctx.input, Fault::StringBrace, pos, pos + 2);
    Found {
        value: false,
        next: pos + 2,
    }
}
