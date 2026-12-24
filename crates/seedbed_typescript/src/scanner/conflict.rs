use super::run::match_pair;
use super::space::scan_line_terminator;
use crate::source::read_byte;

fn ending_at(bytes: &[u8], start: usize, stop: usize) -> bool {
    match scan_line_terminator(bytes, start) {
        Some(next) => next == stop,
        None => false,
    }
}

fn at_line_start(bytes: &[u8], pos: usize) -> bool {
    if pos == 0 {
        return true;
    }
    if ending_at(bytes, pos - 1, pos) {
        return true;
    }
    pos >= 3 && ending_at(bytes, pos - 3, pos)
}

fn marker_byte(byte: u8) -> bool {
    matches!(byte, b'<' | b'|' | b'=' | b'>')
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn remaining_six(bytes: &[u8], pos: usize, byte: u8) -> Option<usize> {
    let Some(second) = match_pair(bytes, pos, byte, byte) else {
        return None;
    };
    let Some(fourth) = match_pair(bytes, second, byte, byte) else {
        return None;
    };
    match_pair(bytes, fourth, byte, byte)
}

#[must_use]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub fn scan_conflict_marker(bytes: &[u8], pos: usize) -> Option<usize> {
    let Some(first) = read_byte(bytes, pos) else {
        return None;
    };
    if !marker_byte(first.value) || !at_line_start(bytes, pos) {
        return None;
    }
    let Some(stop) = remaining_six(bytes, first.next, first.value) else {
        return None;
    };
    let Some(next) = read_byte(bytes, stop) else {
        return None;
    };
    if first.value == b'=' || next.value == b' ' {
        Some(stop)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::scan_conflict_marker;
    use alloc::format;

    #[test]
    fn marker_stops_before_required_lookahead() {
        for byte in [b'<', b'|', b'=', b'>'] {
            let mut input = [byte; 8];
            for len in 0..=7 {
                assert_eq!(scan_conflict_marker(&input[..len], 0), None);
            }
            for tail in 0..=u8::MAX {
                input[7] = tail;
                let expected = (byte == b'=' || tail == b' ').then_some(7);
                assert_eq!(scan_conflict_marker(&input, 0), expected);
            }
            input[7] = b' ';
            for index in 0..7 {
                input[index] = b'!';
                assert_eq!(scan_conflict_marker(&input, 0), None);
                input[index] = byte;
            }
        }
        assert_eq!(scan_conflict_marker(b"!!!!!!! ", 0), None);
        assert_eq!(scan_conflict_marker(b"<<<<<<< ", usize::MAX), None);
    }

    #[test]
    fn line_starts_use_byte_offsets() {
        for prefix in ["", "\r", "\n", "x\r\n", "🍐\u{2028}", "\u{2029}"] {
            let input = format!("{prefix}<<<<<<< branch");
            let pos = prefix.len();
            assert_eq!(scan_conflict_marker(input.as_bytes(), pos), Some(pos + 7));
        }
        for prefix in [" ", "\n\t", "/*🍐*/", "\u{85}", "\u{feff}", "\nxx"] {
            let input = format!("{prefix}=======\n");
            assert_eq!(scan_conflict_marker(input.as_bytes(), prefix.len()), None);
        }
    }
}
