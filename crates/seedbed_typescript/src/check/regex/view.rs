use crate::scanner::string::{Utf16Units, utf16};
use crate::scanner::utf8::{ScalarStep, scan_source_character};
use crate::text::Span;
use alloc::vec::Vec;

pub(super) const BEYOND: u32 = 0x11_0000;

struct Unit {
    code: u32,
    point: u32,
    width: usize,
    span: Span,
}

pub(super) struct View {
    span: Span,
    units: Vec<Unit>,
}

fn scalar(src: &[u8], pos: usize, limit: usize) -> Option<ScalarStep> {
    if pos >= limit {
        return None;
    }
    match scan_source_character(src, pos) {
        Ok(Some(step)) => {
            if step.next <= limit {
                Some(step)
            } else {
                None
            }
        }
        Ok(None) | Err(_) => None,
    }
}

fn single(value: u32, span: Span) -> Unit {
    Unit {
        code: value,
        point: value,
        width: 1,
        span,
    }
}

fn encode(units: &mut Vec<Unit>, value: u32, span: Span) {
    match utf16(value) {
        Utf16Units::Pair(high, low) => {
            units.push(Unit {
                code: high,
                point: value,
                width: 2,
                span,
            });
            units.push(single(low, span));
        }
        Utf16Units::Empty | Utf16Units::Single(_) => units.push(single(value, span)),
    }
}

pub(super) fn view(src: &[u8], start: usize, stop: usize) -> View {
    let mut units = Vec::new();
    let mut pos = start;
    while let Some(step) = scalar(src, pos, stop) {
        let span = Span {
            start: pos,
            stop: step.next,
        };
        encode(&mut units, step.value, span);
        pos = step.next;
    }
    View {
        span: Span { start, stop },
        units,
    }
}

pub(super) fn size(v: &View) -> usize {
    v.units.len()
}

pub(super) fn code(v: &View, pos: usize) -> u32 {
    if pos < v.units.len() {
        return v.units[pos].code;
    }
    BEYOND
}

pub(super) fn ahead(v: &View, pos: usize, more: usize) -> u32 {
    if pos < v.units.len() && more < v.units.len() - pos {
        return v.units[pos + more].code;
    }
    BEYOND
}

#[derive(Clone, Copy)]
pub(super) struct Point {
    pub(super) value: u32,
    pub(super) next: usize,
}

pub(super) fn point(v: &View, pos: usize) -> Point {
    if pos < v.units.len() {
        return Point {
            value: v.units[pos].point,
            next: pos + v.units[pos].width,
        };
    }
    Point {
        value: BEYOND,
        next: pos + 1,
    }
}

fn left(v: &View, pos: usize) -> usize {
    if pos < v.units.len() {
        return v.units[pos].span.start;
    }
    v.span.stop
}

fn right(v: &View, pos: usize) -> usize {
    if pos < v.units.len() {
        return v.units[pos].span.stop;
    }
    v.span.stop
}

pub(super) fn range(v: &View, from: usize, to: usize) -> Span {
    let start = left(v, from);
    if from < to {
        let stop = right(v, to - 1);
        if start < stop {
            return Span { start, stop };
        }
    }
    Span { start, stop: start }
}
