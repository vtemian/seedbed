use super::context::{Context, Found, Mode, expect, sets, wide};
use super::log::{Fault, Log, note};
use super::property_data::{CATEGORY_NAMES, SCRIPT_NAMES, STRINGS, Word, binary, category, script};
use super::view::{View, ahead, code};

fn letter(code: u32) -> Option<u32> {
    match code {
        48..=57 => Some(code - 47),
        65..=90 => Some(code - 54),
        95 => Some(37),
        97..=122 => Some(code - 59),
        _ => None,
    }
}

struct Key {
    word: Word,
    next: usize,
}

fn read_word(v: &View, start: usize) -> Key {
    let mut head = 0;
    let mut tail = 0;
    let mut pos = start;
    while let Some(found) = letter(code(v, pos)) {
        let count = pos - start;
        if count < 21 {
            head = head * 64 + u128::from(found);
        } else if count < 42 {
            tail = tail * 64 + u128::from(found);
        } else {
            head = 0;
        }
        pos += 1;
    }
    Key {
        word: Word { head, tail },
        next: pos,
    }
}

pub(super) fn listed(table: &[Word], word: Word) -> bool {
    let mut i = 0;
    while i < table.len() {
        if table[i].head == word.head && table[i].tail == word.tail {
            return true;
        }
        i += 1;
    }
    false
}

#[derive(Clone, Copy)]
enum Property {
    Category,
    Script,
    Unknown,
}

fn property(word: Word) -> Property {
    if listed(&CATEGORY_NAMES, word) {
        return Property::Category;
    }
    if listed(&SCRIPT_NAMES, word) {
        return Property::Script;
    }
    Property::Unknown
}

fn accepts(kind: Property, word: Word) -> bool {
    match kind {
        Property::Category => category(word),
        Property::Script => script(word),
        Property::Unknown => true,
    }
}

fn unknown(kind: Property) -> bool {
    match kind {
        Property::Unknown => true,
        Property::Category | Property::Script => false,
    }
}

fn pair(v: &View, start: usize, key: &Key, log: &mut Log) -> usize {
    let kind = property(key.word);
    if start == key.next {
        note(log, v, Fault::NameMissing, start, start);
    } else if unknown(kind) {
        note(log, v, Fault::NameInvalid, start, key.next);
    }
    let first = key.next + 1;
    let value = read_word(v, first);
    if value.next == first {
        note(log, v, Fault::ValueMissing, first, first);
    } else if !accepts(kind, value.word) {
        note(log, v, Fault::ValueInvalid, first, value.next);
    }
    value.next
}

fn lone_fault(mode: Mode, negated: bool, word: Word) -> Option<Fault> {
    if listed(&STRINGS, word) {
        if !sets(mode) {
            return Some(Fault::StringProperty);
        }
        if negated {
            return Some(Fault::StringComplement);
        }
        return None;
    }
    if category(word) || binary(word) {
        return None;
    }
    Some(Fault::LoneInvalid)
}

fn single(ctx: &Context, negated: bool, start: usize, key: &Key, log: &mut Log) -> bool {
    let v = &ctx.input;
    if start == key.next {
        note(log, v, Fault::LoneMissing, start, key.next);
        return false;
    }
    if let Some(fault) = lone_fault(ctx.mode, negated, key.word) {
        note(log, v, fault, start, key.next);
        return false;
    }
    listed(&STRINGS, key.word)
}

fn braced(ctx: &Context, pos: usize, negated: bool, log: &mut Log) -> Found {
    let v = &ctx.input;
    let start = pos + 3;
    let key = read_word(v, start);
    let paired = code(v, key.next) == 61;
    let value = !paired && single(ctx, negated, start, &key, log);
    let stop = if paired {
        pair(v, start, &key, log)
    } else {
        key.next
    };
    let next = expect(v, 125, stop, log);
    if !wide(ctx.mode) {
        note(log, v, Fault::PropertyMode, pos, next);
    }
    Found { value, next }
}

pub(super) fn class_escape(ctx: &Context, pos: usize, log: &mut Log) -> Option<Found> {
    let v = &ctx.input;
    let found = ahead(v, pos, 1);
    if matches!(found, 68 | 83 | 87 | 100 | 115 | 119) {
        return Some(Found {
            value: false,
            next: pos + 2,
        });
    }
    if !matches!(found, 80 | 112) {
        return None;
    }
    if ahead(v, pos, 2) == 123 {
        return Some(braced(ctx, pos, found == 80, log));
    }
    if !wide(ctx.mode) {
        return None;
    }
    note(log, v, Fault::PropertyBraces, pos, pos + 2);
    Some(Found {
        value: false,
        next: pos + 2,
    })
}
