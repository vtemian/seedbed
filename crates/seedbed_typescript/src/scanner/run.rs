use super::scan_line_terminator_sequence;
use crate::source::read_byte;

#[derive(Clone, Copy)]
pub(super) enum Run {
    LineText,
    BeforeBreak,
    BeforeClose,
}

#[expect(
    clippy::manual_is_ascii_check,
    reason = "Aeneas has no model for is_ascii_digit"
)]
pub(super) fn digit(byte: u8) -> bool {
    matches!(byte, b'0'..=b'9')
}

pub(super) fn name_start(byte: u8) -> bool {
    matches!(byte, b'$' | b'_' | b'A'..=b'Z' | b'a'..=b'z')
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

fn keep(bytes: &[u8], pos: usize, run: Run) -> bool {
    match run {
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
        if !keep(bytes, pos, run) {
            break;
        }
        pos = step.next;
    }
    pos
}
