use super::file::FirstElement;

#[derive(Clone, Copy)]
pub(super) enum Cursor {
    Done,
    Retain(usize),
    Reparse(usize),
}

fn targets(candidates: &[bool], mut i: usize) -> usize {
    while i < candidates.len() {
        if !candidates[i] {
            return i;
        }
        i += 1;
    }
    i
}

pub(super) fn begin(candidates: &[bool], i: usize) -> Cursor {
    if i == candidates.len() {
        Cursor::Done
    } else if candidates[i] {
        Cursor::Reparse(targets(candidates, i + 1))
    } else {
        Cursor::Retain(i)
    }
}

pub(super) fn advance(
    entries: &[FirstElement],
    candidates: &[bool],
    cursor: Cursor,
    stop: usize,
) -> Cursor {
    match cursor {
        Cursor::Done => Cursor::Done,
        Cursor::Retain(i) => begin(candidates, i + 1),
        Cursor::Reparse(i) => {
            if i == entries.len() {
                return cursor;
            }
            let start = entries[i].start;
            if start == stop {
                return Cursor::Retain(i);
            }
            if stop > start {
                Cursor::Reparse(targets(candidates, i + 1))
            } else {
                cursor
            }
        }
    }
}
