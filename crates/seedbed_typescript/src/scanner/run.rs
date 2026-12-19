use super::scan_line_terminator_sequence;
use crate::source::read_byte;

#[derive(Clone, Copy)]
pub(super) enum Run {
    Space,
    LineText,
    BeforeBreak,
    BeforeClose,
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub(super) fn match_pair(bytes: &[u8], pos: usize, first: u8, second: u8) -> Option<usize> {
    let Some(a) = read_byte(bytes, pos) else {
        return None;
    };
    if a.value != first {
        return None;
    }
    let Some(b) = read_byte(bytes, a.next) else {
        return None;
    };
    if b.value == second {
        Some(b.next)
    } else {
        None
    }
}

fn keep(bytes: &[u8], pos: usize, byte: u8, run: Run) -> bool {
    match run {
        Run::Space => matches!(byte, b'\t' | 11 | 12 | b' '),
        Run::LineText => scan_line_terminator_sequence(bytes, pos).is_none(),
        Run::BeforeBreak => {
            match_pair(bytes, pos, b'*', b'/').is_none()
                && scan_line_terminator_sequence(bytes, pos).is_none()
        }
        Run::BeforeClose => match_pair(bytes, pos, b'*', b'/').is_none(),
    }
}

pub(super) fn scan_run(bytes: &[u8], mut pos: usize, run: Run) -> usize {
    while let Some(step) = read_byte(bytes, pos) {
        if !keep(bytes, pos, step.value, run) {
            break;
        }
        pos = step.next;
    }
    pos
}
