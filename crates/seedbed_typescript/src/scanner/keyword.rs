use super::name::{IdentifierName, scan_identifier_name};
use super::words::WORDS;
use crate::error::LexError;
use crate::token::TokenKind;

#[derive(Clone, Copy)]
pub enum WordClass {
    Reserved,
    FutureReserved,
    Contextual,
}

pub struct WordHit {
    pub identifier: IdentifierName,
    pub kind: TokenKind,
    pub category: WordClass,
}

fn lookup(table: &[(u64, TokenKind, WordClass)], key: u64) -> Option<(TokenKind, WordClass)> {
    let mut low = 0;
    let mut high = table.len();
    while low < high {
        let middle = low + (high - low) / 2;
        let row = table[middle];
        if key == row.0 {
            return Some((row.1, row.2));
        }
        if key < row.0 {
            high = middle;
        } else {
            low = middle + 1;
        }
    }
    None
}

pub(super) fn lookup_word(key: u64) -> Option<(TokenKind, WordClass)> {
    if key == 0 {
        return None;
    }
    lookup(&WORDS, key)
}

fn read_word(bytes: &[u8], pos: usize, contextual: bool) -> Result<Option<WordHit>, LexError> {
    let Some(identifier) = scan_identifier_name(bytes, pos)? else {
        return Ok(None);
    };
    let Some((kind, category)) = lookup_word(identifier.info.key) else {
        return Ok(None);
    };
    if matches!(category, WordClass::Contextual) == contextual {
        Ok(Some(WordHit {
            identifier,
            kind,
            category,
        }))
    } else {
        Ok(None)
    }
}

pub fn scan_keyword(bytes: &[u8], pos: usize) -> Result<Option<WordHit>, LexError> {
    read_word(bytes, pos, false)
}

pub fn scan_contextual_word(bytes: &[u8], pos: usize) -> Result<Option<WordHit>, LexError> {
    read_word(bytes, pos, true)
}

#[cfg(test)]
mod tests {
    use super::{WORDS, WordClass, lookup_word, scan_contextual_word, scan_keyword};
    use crate::{LexError, TokenKind};

    #[test]
    fn search_finds_every_entry_and_misses_the_gaps() {
        let mut previous = 0;
        for (key, kind, category) in WORDS {
            assert!(previous < key);
            let Some((found, class)) = lookup_word(key) else {
                panic!("{key}");
            };
            assert!(found == kind);
            assert_eq!(
                core::mem::discriminant(&class),
                core::mem::discriminant(&category)
            );
            if previous + 1 < key {
                assert!(lookup_word(previous + 1).is_none());
                assert!(lookup_word(key - 1).is_none());
            }
            previous = key;
        }
        assert!(lookup_word(0).is_none());
        assert!(lookup_word(previous + 1).is_none());
        assert!(lookup_word(u64::MAX).is_none());
    }

    #[test]
    fn spelling_and_escape_flags_survive_classification() {
        let Ok(Some(hit)) = scan_keyword(br".\u0069f(", 1) else {
            panic!();
        };
        assert!(matches!(hit.kind, TokenKind::KwIf));
        assert!(matches!(hit.category, WordClass::Reserved));
        assert_eq!(
            (hit.identifier.span.start, hit.identifier.span.stop),
            (1, 8)
        );
        assert!(hit.identifier.info.fixed);
        assert!(!hit.identifier.info.braced);
        let Ok(Some(hit)) = scan_keyword(br"y\u{69}eld", 0) else {
            panic!();
        };
        assert!(matches!(hit.kind, TokenKind::KwYield));
        assert!(matches!(hit.category, WordClass::FutureReserved));
        assert!(hit.identifier.info.braced);
        let Ok(Some(hit)) = scan_contextual_word(br"\u0061\u{73}", 0) else {
            panic!();
        };
        assert!(matches!(hit.kind, TokenKind::KwAs));
        assert!(matches!(hit.category, WordClass::Contextual));
        assert!(hit.identifier.info.fixed && hit.identifier.info.braced);
        assert!(matches!(scan_keyword(b"as", 0), Ok(None)));
        assert!(matches!(scan_contextual_word(b"if", 0), Ok(None)));
    }

    #[test]
    fn only_a_complete_name_can_be_a_word() {
        for scan in [scan_keyword, scan_contextual_word] {
            for s in [
                "ifx",
                "if0",
                "if𐐀",
                "If",
                "#if",
                r"\u0069z\u{66}",
                "constructora",
                "1",
            ] {
                assert!(matches!(scan(s.as_bytes(), 0), Ok(None)), "{s}");
            }
            assert!(matches!(
                scan(br"if\u{30", 0),
                Err(LexError::UnexpectedEndOfText { offset: 7 })
            ));
        }
    }
}
