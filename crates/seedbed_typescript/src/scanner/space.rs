use super::utf8::scan_source_character;

pub(crate) fn is_white_space(value: u32) -> bool {
    match value {
        9 | 11 | 12 | 32 | 0x85 | 0xA0 | 0x1680 | 0x202F | 0x205F | 0x3000 | 0xFEFF => true,
        _ => matches!(value, 0x2000..=0x200B),
    }
}

#[must_use]
pub fn scan_white_space(bytes: &[u8], pos: usize) -> Option<usize> {
    let Ok(Some(step)) = scan_source_character(bytes, pos) else {
        return None;
    };
    if is_white_space(step.value) {
        Some(step.next)
    } else {
        None
    }
}

#[must_use]
pub fn scan_line_terminator(bytes: &[u8], pos: usize) -> Option<usize> {
    let Ok(Some(step)) = scan_source_character(bytes, pos) else {
        return None;
    };
    if matches!(step.value, 10 | 13 | 0x2028 | 0x2029) {
        Some(step.next)
    } else {
        None
    }
}

#[must_use]
pub fn space_run(bytes: &[u8], mut pos: usize) -> usize {
    while let Some(next) = scan_white_space(bytes, pos) {
        pos = next;
    }
    pos
}
