use super::hex::{hex_run, rest, unclosed};
use super::log::{Fault, Log, note};
use super::view::{Point, View, ahead, code, point, size};
use crate::scanner::identifier::{is_identifier_part, is_identifier_start};
use alloc::vec::Vec;

pub(super) struct Name {
    pub(super) letters: Vec<u32>,
    pub(super) next: usize,
}

fn copy(v: &View, from: usize, to: usize, letters: &mut Vec<u32>) {
    let mut pos = from;
    while pos < to {
        letters.push(code(v, pos));
        pos += 1;
    }
}

fn escaped(v: &View, pos: usize) -> Option<Point> {
    if code(v, pos) != 92 || ahead(v, pos, 1) != 117 {
        return None;
    }
    let run = if ahead(v, pos, 2) == 123 {
        hex_run(v, pos + 3, rest(v, pos + 3))
    } else {
        let run = hex_run(v, pos + 2, 4);
        if run.next - pos != 6 {
            return None;
        }
        run
    };
    if !is_identifier_part(run.value) {
        return None;
    }
    Some(run)
}

fn written(v: &View, pos: usize, run: &Point, letters: &mut Vec<u32>, log: &mut Log) -> usize {
    if ahead(v, pos, 2) != 123 {
        letters.push(run.value);
        return run.next;
    }
    if code(v, run.next) == 125 {
        letters.push(run.value);
        return run.next + 1;
    }
    copy(v, pos, run.next, letters);
    note(log, v, unclosed(v, run.next), run.next, run.next);
    run.next
}

fn part(v: &View, pos: usize, letters: &mut Vec<u32>, log: &mut Log) -> usize {
    if pos >= size(v) {
        return pos;
    }
    let found = point(v, pos);
    if is_identifier_part(found.value) {
        letters.push(found.value);
        return found.next;
    }
    if let Some(run) = escaped(v, pos) {
        return written(v, pos, &run, letters, log);
    }
    pos
}

pub(super) fn group_name(v: &View, pos: usize, log: &mut Log) -> Name {
    let mut letters = Vec::new();
    let first = point(v, pos);
    if !is_identifier_start(first.value) {
        note(log, v, Fault::GroupName, pos, pos);
        return Name { letters, next: pos };
    }
    letters.push(first.value);
    let mut pos = first.next;
    loop {
        let next = part(v, pos, &mut letters, log);
        if next == pos {
            return Name { letters, next };
        }
        pos = next;
    }
}

fn named_head(v: &View, pos: usize) -> bool {
    code(v, pos) == 40
        && ahead(v, pos, 1) == 63
        && ahead(v, pos, 2) == 60
        && !matches!(ahead(v, pos, 3), 33 | 61)
}

pub(super) fn has_named_capture(v: &View) -> bool {
    let mut escaped = false;
    let mut in_class = false;
    let mut pos = 0;
    while pos < size(v) {
        let found = code(v, pos);
        if escaped {
            escaped = false;
        } else {
            if !in_class && found == 47 {
                return false;
            }
            if !in_class && named_head(v, pos) {
                return true;
            }
            escaped = found == 92;
            in_class = found == 91 || (in_class && found != 93);
        }
        pos += 1;
    }
    false
}
