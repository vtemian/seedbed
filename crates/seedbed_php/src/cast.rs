use crate::blanks_end;
use crate::keyword::starts_word;
use crate::label::tail_end;
use crate::tags::byte_is;

#[derive(Clone, Copy)]
pub enum CastStatus {
    Ordinary,
    Deprecated,
    Removed,
    Unsupported,
}

pub struct Cast {
    pub kind: u16,
    pub status: CastStatus,
    pub stop: usize,
}

type Entry = ([u8; 7], u8, u16, CastStatus);

const FORMS: [Option<Entry>; 32] = [
    Some((*b"binary ", 6, 383, CastStatus::Deprecated)),
    None,
    Some((*b"double ", 6, 382, CastStatus::Deprecated)),
    None,
    None,
    Some((*b"boolean", 7, 386, CastStatus::Deprecated)),
    Some((*b"real   ", 4, 382, CastStatus::Removed)),
    None,
    None,
    None,
    Some((*b"void   ", 4, 388, CastStatus::Ordinary)),
    None,
    Some((*b"integer", 7, 381, CastStatus::Deprecated)),
    Some((*b"object ", 6, 385, CastStatus::Ordinary)),
    Some((*b"unset  ", 5, 387, CastStatus::Unsupported)),
    None,
    None,
    Some((*b"string ", 6, 383, CastStatus::Ordinary)),
    None,
    None,
    None,
    None,
    Some((*b"bool   ", 4, 386, CastStatus::Ordinary)),
    None,
    Some((*b"int    ", 3, 381, CastStatus::Ordinary)),
    None,
    Some((*b"array  ", 5, 384, CastStatus::Ordinary)),
    None,
    None,
    None,
    None,
    Some((*b"float  ", 5, 382, CastStatus::Ordinary)),
];

fn form(text: &[u8]) -> Option<(u16, CastStatus)> {
    let n = text.len();
    if !matches!(n, 3..=7) {
        return None;
    }
    let slot = (usize::from(text[0]) + 5 * n) % 32;
    let entry = FORMS[slot];
    match entry {
        Some((bytes, width, kind, status)) => {
            let word: &[u8] = &bytes;
            if n == usize::from(width) && starts_word(text, 0, &word[0..n]) {
                Some((kind, status))
            } else {
                None
            }
        }
        None => None,
    }
}

#[must_use]
pub fn read_cast(source: &[u8], pos: usize) -> Option<Cast> {
    if !byte_is(source, pos, 0, b'(') {
        return None;
    }
    let start = blanks_end(source, pos + 1);
    let end = tail_end(source, start);
    if let Some((kind, status)) = form(&source[start..end]) {
        let close = blanks_end(source, end);
        if byte_is(source, close, 0, b')') {
            return Some(Cast {
                kind,
                status,
                stop: close + 1,
            });
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::{CastStatus, FORMS, form, read_cast};

    #[test]
    fn all_forms_and_collisions() {
        let mut count = 0;
        for (bytes, width, kind, status) in FORMS.into_iter().flatten() {
            let word = &bytes[..usize::from(width)];
            let input = [b" ( \t", word, b"\t )$x;"].concat();
            let hit = read_cast(&input.to_ascii_uppercase(), 1).unwrap();
            assert_eq!(hit.kind, kind);
            assert_eq!(hit.stop, input.len() - 3);
            assert_eq!(
                core::mem::discriminant(&hit.status),
                core::mem::discriminant(&status)
            );
            let mut other = word.to_vec();
            other[1] = b'_';
            assert!(form(&other).is_none());
            count += 1;
        }
        assert_eq!(count, 13);
    }

    #[test]
    fn raw_diagnostic_categories() {
        assert!(matches!(
            read_cast(b"(void)", 0).unwrap().status,
            CastStatus::Ordinary
        ));
        assert!(matches!(
            read_cast(b"(binary)", 0).unwrap().status,
            CastStatus::Deprecated
        ));
        assert!(matches!(
            read_cast(b"(real)", 0).unwrap().status,
            CastStatus::Removed
        ));
        assert!(matches!(
            read_cast(b"(unset)", 0).unwrap().status,
            CastStatus::Unsupported
        ));
    }

    #[test]
    fn strict_boundaries() {
        for input in [
            b"".as_slice(),
            b"(",
            b"(int",
            b"(int\n)",
            b"(\rint)",
            b"(int\0)",
            b"(int2)",
            b"(integer_)",
            b"(double\xff)",
            b"(/* */int)",
            b"Int)",
        ] {
            assert!(read_cast(input, 0).is_none());
        }
        assert!(read_cast(b"(int)", usize::MAX).is_none());
        assert_eq!(read_cast(b"(int))", 0).unwrap().stop, 5);
    }
}
