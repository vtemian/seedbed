use crate::error::LexError;
use crate::lexer::cursor::{FORM_FEED, byte_at, is_digit, is_name_start};
use crate::lexer::name::decode;

pub(crate) const BYTE_ORDER_MARK_WIDTH: usize = 3;
const ASCII_BLOCK_WIDTH: usize = 32;
const TEXT_WINDOW: usize = 1024;

#[derive(Clone, Copy)]
enum Run {
    LineBlank,
    SpaceOrTab,
    EncodingName,
    LineText,
}

pub(crate) fn has_byte_order_mark(source: &[u8]) -> bool {
    byte_at(source, 0) == 0xEF && byte_at(source, 1) == 0xBB && byte_at(source, 2) == 0xBF
}

pub(crate) fn check_text(source: &[u8]) -> Result<(), LexError> {
    let mut pos = 0;
    while pos < source.len() {
        if ascii_block(source, pos) {
            pos += ASCII_BLOCK_WIDTH;
        } else {
            pos = check_window(source, pos)?;
        }
    }
    Ok(())
}

fn check_window(source: &[u8], start: usize) -> Result<usize, LexError> {
    let stop = if source.len() - start < TEXT_WINDOW {
        source.len()
    } else {
        start + TEXT_WINDOW
    };
    let mut pos = start;
    while pos < stop {
        pos = text_character_end(source, pos)?;
    }
    Ok(pos)
}

fn ascii_block(source: &[u8], pos: usize) -> bool {
    if source.len() - pos < ASCII_BLOCK_WIDTH {
        return false;
    }
    let mut index = 0;
    let mut valid = true;
    while index < ASCII_BLOCK_WIDTH {
        let byte = source[pos + index];
        if byte == 0 || byte >= 0x80 {
            valid = false;
        }
        index += 1;
    }
    valid
}

fn text_character_end(source: &[u8], pos: usize) -> Result<usize, LexError> {
    let byte = source[pos];
    if byte == 0 {
        return Err(LexError::NullByte { offset: pos });
    }
    if byte < 0x80 {
        return Ok(pos + 1);
    }
    match decode(source, pos) {
        Some((_, width)) => Ok(pos + width),
        None => Err(LexError::UnexpectedByte { offset: pos }),
    }
}

fn in_run(byte: u8, run: Run) -> bool {
    match run {
        Run::LineBlank => byte == b' ' || byte == b'\t' || byte == FORM_FEED,
        Run::SpaceOrTab => byte == b' ' || byte == b'\t',
        Run::EncodingName => is_name_start(byte) || is_digit(byte) || byte == b'-' || byte == b'.',
        Run::LineText => byte != b'\n',
    }
}

fn scan_run(source: &[u8], start: usize, run: Run) -> usize {
    let mut pos = start;
    while pos < source.len() && in_run(source[pos], run) {
        pos += 1;
    }
    pos
}

pub(crate) fn check_declaration(source: &[u8], start: usize, marked: bool) -> Result<(), LexError> {
    let first_end = scan_run(source, start, Run::LineText);
    let found = match declared_name(source, start, first_end) {
        Some(name) => Some(name),
        None => second_line_name(source, start, first_end),
    };
    match found {
        Some((begin, end)) => check_name(source, begin, end, marked),
        None => Ok(()),
    }
}

fn second_line_name(source: &[u8], start: usize, first_end: usize) -> Option<(usize, usize)> {
    if !blank_or_comment(source, start) || first_end >= source.len() {
        return None;
    }
    let second = first_end + 1;
    let second_end = scan_run(source, second, Run::LineText);
    declared_name(source, second, second_end)
}

fn blank_or_comment(source: &[u8], start: usize) -> bool {
    let pos = scan_run(source, start, Run::LineBlank);
    let byte = byte_at(source, pos);
    pos >= source.len() || byte == b'#' || byte == b'\r' || byte == b'\n'
}

fn declared_name(source: &[u8], start: usize, end: usize) -> Option<(usize, usize)> {
    let hash = scan_run(source, start, Run::LineBlank);
    if hash >= end || source[hash] != b'#' {
        return None;
    }
    let mut pos = hash + 1;
    while pos < end {
        if at_coding(source, pos) {
            let begin = scan_run(source, pos + 7, Run::SpaceOrTab);
            let name_end = scan_run(source, begin, Run::EncodingName);
            if name_end > begin {
                return Some((begin, name_end));
            }
        }
        pos += 1;
    }
    None
}

fn at_coding(source: &[u8], pos: usize) -> bool {
    if source.len() - pos < 7 {
        return false;
    }
    let mark = source[pos + 6];
    source[pos] == b'c'
        && source[pos + 1] == b'o'
        && source[pos + 2] == b'd'
        && source[pos + 3] == b'i'
        && source[pos + 4] == b'n'
        && source[pos + 5] == b'g'
        && (mark == b':' || mark == b'=')
}

fn check_name(source: &[u8], begin: usize, end: usize, marked: bool) -> Result<(), LexError> {
    if names_utf_8(source, begin, end) || (!marked && names_utf8(source, begin, end)) {
        Ok(())
    } else {
        Err(LexError::UnsupportedEncoding { offset: begin })
    }
}

fn either(byte: u8, lower: u8, upper: u8) -> bool {
    byte == lower || byte == upper
}

fn starts_utf(source: &[u8], begin: usize) -> bool {
    either(byte_at(source, begin), b'u', b'U')
        && either(byte_at(source, begin + 1), b't', b'T')
        && either(byte_at(source, begin + 2), b'f', b'F')
}

fn names_utf_8(source: &[u8], begin: usize, end: usize) -> bool {
    let width = end - begin;
    width >= 5
        && starts_utf(source, begin)
        && either(byte_at(source, begin + 3), b'-', b'_')
        && byte_at(source, begin + 4) == b'8'
        && (width == 5 || either(byte_at(source, begin + 5), b'-', b'_'))
}

fn alias_if(test: bool, yes: u8, no: u8) -> u8 {
    if test { yes } else { no }
}

fn alias_cp(state: u8, byte: u8) -> u8 {
    match state {
        15 => alias_if(either(byte, b'p', b'P'), 16, 22),
        16 => alias_if(byte == b'6', 17, 22),
        17 => alias_if(byte == b'5', 18, 22),
        18 => alias_if(byte == b'0', 19, 22),
        19 => alias_if(byte == b'0', 20, 22),
        20 => alias_if(byte == b'1', 21, 22),
        21 => alias_if(either(byte, b'-', b'_'), 21, 22),
        _ => 22,
    }
}

fn alias_ucs(state: u8, byte: u8) -> u8 {
    let sep = either(byte, b'-', b'_');
    let u = either(byte, b'u', b'U');
    match state {
        9 => alias_if(sep, 10, alias_if(byte == b'.', 11, 22)),
        10 => alias_if(sep, 10, alias_if(u, 12, 22)),
        11 => alias_if(u, 12, 22),
        12 => alias_if(either(byte, b'c', b'C'), 13, 22),
        13 => alias_if(either(byte, b's', b'S'), 14, 22),
        14 => alias_if(either(byte, b'2', b'4'), 21, 22),
        _ => alias_cp(state, byte),
    }
}

fn alias_step(state: u8, byte: u8) -> u8 {
    let sep = either(byte, b'-', b'_');
    match state {
        0 => {
            let cp = alias_if(either(byte, b'c', b'C'), 15, 22);
            alias_if(sep, 0, alias_if(either(byte, b'u', b'U'), 1, cp))
        }
        1 => alias_if(either(byte, b't', b'T'), 2, alias_if(byte == b'8', 21, 22)),
        2 => alias_if(either(byte, b'f', b'F'), 3, 22),
        3 => alias_if(sep, 4, alias_if(byte == b'8', 9, 22)),
        4 => alias_if(sep, 4, alias_if(byte == b'8', 5, 22)),
        5 => alias_if(sep, 6, 22),
        6 => alias_if(sep, 6, alias_if(either(byte, b's', b'S'), 7, 22)),
        7 => alias_if(either(byte, b'i', b'I'), 8, 22),
        8 => alias_if(either(byte, b'g', b'G'), 21, 22),
        _ => alias_ucs(state, byte),
    }
}

fn alias_accept(state: u8) -> bool {
    matches!(state, 3 | 4 | 5 | 6 | 9 | 10 | 21)
}

fn names_utf8(source: &[u8], begin: usize, end: usize) -> bool {
    let mut state = 0;
    let mut pos = begin;
    while pos < end {
        state = alias_step(state, source[pos]);
        pos += 1;
    }
    alias_accept(state)
}

#[cfg(test)]
mod tests {
    use super::{ASCII_BLOCK_WIDTH, LexError, TEXT_WINDOW, check_text};

    #[test]
    fn text_errors_keep_their_offsets_in_blocks_and_tails() {
        let mut source = [b'x'; 2 * ASCII_BLOCK_WIDTH + 1];
        for i in 0..source.len() {
            source[i] = 0;
            assert!(
                matches!(check_text(&source), Err(LexError::NullByte { offset }) if offset == i)
            );
            source[i] = 0x80;
            assert!(
                matches!(check_text(&source), Err(LexError::UnexpectedByte { offset }) if offset == i)
            );
            source[i] = b'x';
        }
    }

    #[test]
    fn utf8_can_span_a_block_boundary() {
        let mut source = [b'x'; 3 * ASCII_BLOCK_WIDTH];
        let start = ASCII_BLOCK_WIDTH - 1;
        source[start..start + 4].copy_from_slice("𝑥".as_bytes());
        assert!(check_text(&source).is_ok());
        assert!(
            matches!(check_text(&source[..start + 3]), Err(LexError::UnexpectedByte { offset }) if offset == start)
        );
        source[start + 2] = 0;
        assert!(
            matches!(check_text(&source), Err(LexError::UnexpectedByte { offset }) if offset == start)
        );
    }

    #[test]
    fn block_checks_resume_after_a_complete_character() {
        let mut source = [b'x'; TEXT_WINDOW + 3 * ASCII_BLOCK_WIDTH];
        source[..2].copy_from_slice("α".as_bytes());
        let start = TEXT_WINDOW - 1;
        source[start..start + 4].copy_from_slice("𝑥".as_bytes());
        assert!(check_text(&source).is_ok());
        let error = start + 4 + ASCII_BLOCK_WIDTH;
        source[error] = 0;
        assert!(
            matches!(check_text(&source), Err(LexError::NullByte { offset }) if offset == error)
        );
        source[start + 3] = 0;
        assert!(
            matches!(check_text(&source), Err(LexError::UnexpectedByte { offset }) if offset == start)
        );
    }
}
