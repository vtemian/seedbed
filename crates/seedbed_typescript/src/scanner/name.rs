use super::escape::{EscapeForm, scan_unicode_escape};
use super::identifier::{IdentifierUnit, scan_identifier_part, scan_identifier_start};
use super::match_byte;
use super::utf8::scan_source_character;
use crate::error::LexError;
use crate::text::Span;

pub struct NameInfo {
    pub(super) key: u64,
    pub fixed: bool,
    pub braced: bool,
}

pub struct IdentifierName {
    pub span: Span,
    pub info: NameInfo,
}

fn word_step(key: u64, code: u32) -> u64 {
    if key == 0 || key >= 1 << 55 || !matches!(code, 97..=122) {
        return 0;
    }
    32 * key + u64::from(code - 97)
}

fn add(info: &NameInfo, unit: &IdentifierUnit) -> NameInfo {
    NameInfo {
        key: word_step(info.key, unit.value),
        fixed: info.fixed || matches!(unit.escape, Some(EscapeForm::Fixed)),
        braced: info.braced || matches!(unit.escape, Some(EscapeForm::Braced)),
    }
}

fn continuation(bytes: &[u8], pos: usize, jsx: bool) -> Result<Option<IdentifierUnit>, LexError> {
    let hyphen = if jsx {
        match_byte(bytes, pos, b'-')
    } else {
        None
    };
    match hyphen {
        Some(next) => Ok(Some(IdentifierUnit {
            value: 45,
            next,
            escape: None,
        })),
        None => scan_identifier_part(bytes, pos),
    }
}

pub(super) fn read_name(
    bytes: &[u8],
    start: usize,
    jsx: bool,
) -> Result<Option<IdentifierName>, LexError> {
    let Some(mut unit) = scan_identifier_start(bytes, start)? else {
        return Ok(None);
    };
    let mut info = NameInfo {
        key: 1,
        fixed: false,
        braced: false,
    };
    loop {
        info = add(&info, &unit);
        let stop = unit.next;
        let Some(next) = continuation(bytes, stop, jsx)? else {
            return Ok(Some(IdentifierName {
                span: Span { start, stop },
                info,
            }));
        };
        unit = next;
    }
}

pub fn scan_identifier_name(bytes: &[u8], pos: usize) -> Result<Option<IdentifierName>, LexError> {
    read_name(bytes, pos, false)
}

pub fn scan_jsx_identifier(bytes: &[u8], pos: usize) -> Result<Option<IdentifierName>, LexError> {
    read_name(bytes, pos, true)
}

pub fn scan_private_identifier(
    bytes: &[u8],
    pos: usize,
) -> Result<Option<IdentifierName>, LexError> {
    let Some(start) = match_byte(bytes, pos, b'#') else {
        return Ok(None);
    };
    let Some(mut id) = scan_identifier_name(bytes, start)? else {
        return Err(LexError::UnexpectedByte { offset: pos });
    };
    id.span.start = pos;
    id.info.key = 0;
    Ok(Some(id))
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn decode_name_unit(bytes: &[u8], pos: usize) -> Option<IdentifierUnit> {
    let Ok(Some(step)) = scan_source_character(bytes, pos) else {
        return None;
    };
    if step.value == 92 {
        let Some(e) = scan_unicode_escape(bytes, pos) else {
            return None;
        };
        return Some(IdentifierUnit {
            value: e.value,
            next: e.next,
            escape: Some(e.form),
        });
    }
    Some(IdentifierUnit {
        value: step.value,
        next: step.next,
        escape: None,
    })
}

#[must_use]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub fn replay_unit(bytes: &[u8], pos: usize, stop: usize) -> Option<IdentifierUnit> {
    if pos >= stop {
        return None;
    }
    let Some(unit) = decode_name_unit(bytes, pos) else {
        return None;
    };
    if unit.next <= stop { Some(unit) } else { None }
}

#[cfg(test)]
mod tests {
    use super::{scan_identifier_name, scan_private_identifier, word_step};

    #[test]
    fn word_keys_use_only_lowercase_names_of_at_most_eleven_letters() {
        for (src, key) in [
            ("if", 1285),
            (r"\u0069\u{66}", 1285),
            ("aaaaaaaaaaa", 1 << 55),
            ("aaaaaaaaaaaa", 0),
            ("If", 0),
            ("a1if", 0),
            ("a𐐀if", 0),
        ] {
            let Ok(Some(id)) = scan_identifier_name(src.as_bytes(), 0) else {
                panic!("{src}");
            };
            assert_eq!(id.info.key, key);
        }
        let Ok(Some(id)) = scan_private_identifier(b"#if", 0) else {
            panic!();
        };
        assert_eq!(id.info.key, 0);
        assert_eq!(word_step(u64::MAX, 122), 0);
        assert_eq!(word_step(1, u32::MAX), 0);
    }
}
