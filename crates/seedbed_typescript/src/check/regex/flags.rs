use super::context::{Mode, expect};
use super::log::{Fault, Log, note};
use super::view::{View, code, point, size};
use crate::scanner::identifier::is_identifier_part;

fn bit(code: u32) -> u8 {
    match code {
        100 => 1,
        103 => 2,
        105 => 4,
        109 => 8,
        115 => 16,
        117 => 32,
        118 => 64,
        121 => 128,
        _ => 0,
    }
}

fn contains(seen: u8, flag: u8) -> bool {
    seen & flag != 0
}

fn fault(inline: bool, seen: u8, flag: u8) -> Option<Fault> {
    if flag == 0 {
        return Some(Fault::UnknownFlag);
    }
    if contains(seen, flag) {
        return Some(Fault::DuplicateFlag);
    }
    if inline && !contains(28, flag) {
        return Some(Fault::ToggleFlag);
    }
    if (flag == 32 && contains(seen, 64)) || (flag == 64 && contains(seen, 32)) {
        return Some(Fault::ConflictingFlags);
    }
    None
}

#[derive(Clone, Copy)]
struct Flags {
    seen: u8,
    next: usize,
}

fn flag_at(v: &View, pos: usize) -> Option<(u8, usize)> {
    if pos >= size(v) {
        return None;
    }
    let found = point(v, pos);
    if !is_identifier_part(found.value) {
        return None;
    }
    Some((bit(found.value), found.next))
}

fn scan(v: &View, inline: bool, start: Flags, log: &mut Log) -> Flags {
    let mut seen = start.seen;
    let mut pos = start.next;
    while let Some((flag, next)) = flag_at(v, pos) {
        match fault(inline, seen, flag) {
            Some(found) => note(log, v, found, pos, next),
            None => seen |= flag,
        }
        pos = next;
    }
    Flags { seen, next: pos }
}

pub(super) fn read_flags(v: &View, log: &mut Log) -> Mode {
    let found = scan(v, false, Flags { seen: 0, next: 0 }, log);
    if contains(found.seen, 32) {
        return Mode::Unicode;
    }
    if contains(found.seen, 64) {
        return Mode::Sets;
    }
    Mode::Legacy
}

pub(super) fn modifiers(v: &View, pos: usize, log: &mut Log) -> usize {
    let set = scan(v, true, Flags { seen: 0, next: pos }, log);
    if code(v, set.next) != 45 {
        return expect(v, 58, set.next, log);
    }
    let start = Flags {
        seen: set.seen,
        next: set.next + 1,
    };
    let clear = scan(v, true, start, log);
    if clear.next == pos + 1 {
        note(log, v, Fault::EmptyModifiers, pos, clear.next);
    }
    expect(v, 58, clear.next, log)
}
