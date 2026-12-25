use super::context::{Context, expect, wide};
use super::flags::modifiers;
use super::log::{Fault, Log, note};
use super::name::group_name;
use super::quantifier::digits_end;
use super::view::{View, ahead, code, size};
use alloc::vec::Vec;

struct NameReference {
    letters: Vec<u32>,
    start: usize,
    stop: usize,
}

struct IndexReference {
    index: usize,
    start: usize,
    stop: usize,
}

#[derive(Clone, Copy)]
struct Frame {
    base: usize,
    quantifiable: bool,
}

pub(super) struct Groups {
    count: usize,
    names: Vec<Vec<u32>>,
    visible: Vec<usize>,
    shown: usize,
    base: usize,
    frames: Vec<Frame>,
    live: usize,
    named: Vec<NameReference>,
    decimal: Vec<IndexReference>,
}

pub(super) fn no_groups() -> Groups {
    Groups {
        count: 0,
        names: Vec::new(),
        visible: Vec::new(),
        shown: 0,
        base: 0,
        frames: Vec::new(),
        live: 0,
        named: Vec::new(),
        decimal: Vec::new(),
    }
}

pub(super) fn open_count(g: &Groups) -> usize {
    g.live
}

pub(super) fn branch(g: &mut Groups) {
    g.shown = g.base;
}

fn enter(g: &mut Groups, quantifiable: bool) {
    let frame = Frame {
        base: g.base,
        quantifiable,
    };
    if g.live < g.frames.len() {
        g.frames[g.live] = frame;
    } else {
        g.frames.push(frame);
    }
    g.live += 1;
    g.base = g.shown;
}

pub(super) fn leave(g: &mut Groups) -> Option<bool> {
    if g.live == 0 {
        return None;
    }
    g.live -= 1;
    let frame = g.frames[g.live];
    g.shown = g.base;
    g.base = frame.base;
    Some(frame.quantifiable)
}

fn same_letters(a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn is_visible(g: &Groups, letters: &[u32]) -> bool {
    let mut i = 0;
    while i < g.shown {
        if same_letters(&g.names[g.visible[i]], letters) {
            return true;
        }
        i += 1;
    }
    false
}

fn is_declared(names: &[Vec<u32>], letters: &[u32]) -> bool {
    let mut i = 0;
    while i < names.len() {
        if same_letters(&names[i], letters) {
            return true;
        }
        i += 1;
    }
    false
}

fn declare(g: &mut Groups, letters: Vec<u32>) {
    let index = g.names.len();
    if g.shown < g.visible.len() {
        g.visible[g.shown] = index;
    } else {
        g.visible.push(index);
    }
    g.shown += 1;
    g.names.push(letters);
}

fn named_group(v: &View, g: &mut Groups, start: usize, log: &mut Log) -> usize {
    let name = group_name(v, start, log);
    if is_visible(g, &name.letters) {
        note(log, v, Fault::DuplicateName, start, name.next);
    } else if !name.letters.is_empty() {
        declare(g, name.letters);
    }
    let next = expect(v, 62, name.next, log);
    enter(g, true);
    next
}

fn angled(ctx: &Context, g: &mut Groups, pos: usize, log: &mut Log) -> usize {
    if matches!(ahead(&ctx.input, pos, 3), 33 | 61) {
        enter(g, false);
        return pos + 4;
    }
    g.count += 1;
    named_group(&ctx.input, g, pos + 3, log)
}

pub(super) fn open_group(ctx: &Context, g: &mut Groups, pos: usize, log: &mut Log) -> usize {
    if ahead(&ctx.input, pos, 1) != 63 {
        g.count += 1;
        enter(g, true);
        return pos + 1;
    }
    match ahead(&ctx.input, pos, 2) {
        33 | 61 => {
            enter(g, !wide(ctx.mode));
            pos + 3
        }
        60 => angled(ctx, g, pos, log),
        _ => {
            let next = modifiers(&ctx.input, pos + 2, log);
            enter(g, true);
            next
        }
    }
}

pub(super) fn named_reference(ctx: &Context, g: &mut Groups, pos: usize, log: &mut Log) -> usize {
    let v = &ctx.input;
    if ahead(v, pos, 2) != 60 {
        if wide(ctx.mode) || ctx.named {
            note(log, v, Fault::ReferenceSyntax, pos, pos + 2);
        }
        return pos + 2;
    }
    let start = pos + 3;
    let name = group_name(v, start, log);
    let next = expect(v, 62, name.next, log);
    if !name.letters.is_empty() {
        g.named.push(NameReference {
            letters: name.letters,
            start,
            stop: name.next,
        });
    }
    next
}

fn digit_value(code: u32) -> usize {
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

fn append(value: usize, digit: usize, limit: usize) -> usize {
    if value > limit / 10 || digit > limit - value * 10 {
        return limit + 1;
    }
    value * 10 + digit
}

fn index_value(v: &View, start: usize, stop: usize) -> usize {
    let mut value = 0;
    let mut pos = start;
    while pos < stop {
        value = append(value, digit_value(code(v, pos)), size(v));
        pos += 1;
    }
    value
}

pub(super) fn decimal_reference(v: &View, g: &mut Groups, pos: usize) -> usize {
    let start = pos + 1;
    let stop = digits_end(v, start);
    g.decimal.push(IndexReference {
        index: index_value(v, start, stop),
        start,
        stop,
    });
    stop
}

fn resolve_name(v: &View, names: &[Vec<u32>], found: &NameReference, log: &mut Log) {
    if !is_declared(names, &found.letters) {
        note(log, v, Fault::UnknownName, found.start, found.stop);
    }
}

fn resolve_names(v: &View, g: &Groups, log: &mut Log) {
    let mut i = 0;
    while i < g.named.len() {
        resolve_name(v, &g.names, &g.named[i], log);
        i += 1;
    }
}

fn resolve_index(v: &View, count: usize, found: &IndexReference, log: &mut Log) {
    if found.index > count {
        let fault = if count == 0 {
            Fault::NoCapture
        } else {
            Fault::UnknownIndex
        };
        note(log, v, fault, found.start, found.stop);
    }
}

fn resolve_indices(v: &View, g: &Groups, log: &mut Log) {
    let mut i = 0;
    while i < g.decimal.len() {
        resolve_index(v, g.count, &g.decimal[i], log);
        i += 1;
    }
}

pub(super) fn resolve(v: &View, g: &Groups, log: &mut Log) {
    resolve_names(v, g, log);
    resolve_indices(v, g, log);
}
