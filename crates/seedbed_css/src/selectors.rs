mod anb;
mod anb_token;
mod argument;
mod attribute;
mod check;
mod member;
mod n_term;
mod namespace;
mod position;
mod pseudos;
mod read;
mod subject;

use crate::CssRun;
use crate::run::run_point;
use crate::spelling::ascii_lower;
pub use anb::{CssAnb, anb_complete, anb_step};
pub use anb_token::{CssAnbToken, anb_token};
pub use argument::{CssArgument, argument_complete, argument_step};
pub use attribute::{CssAttribute, attribute_complete, attribute_step};
pub use check::{
    CssAttributeCursor, CssSelectorCursor, CssSelectorDiagnostic, CssSelectorIssue,
    advance_attribute, advance_selector,
};
pub use member::{CssSelectorMember, advance_member};
pub use n_term::{CssNTerm, n_term};
pub use namespace::namespace_bound;
pub use position::{CssPosition, selector_complete, selector_step};
pub use pseudos::CssPseudo;
use pseudos::PSEUDOS;
pub use read::{CssPseudoContext, read_pseudo};
pub use subject::{CssSubject, pseudo_step};

fn extend(key: u128, c: u32) -> u128 {
    if key == 0 || key >= 1 << 123 {
        return 0;
    }
    match c {
        45 => 32 * key,
        97..=122 => 32 * key + u128::from(c - 96),
        _ => 0,
    }
}

fn name_key(source: &[u8], mut pos: usize, stop: usize) -> u128 {
    let mut key = 1;
    while pos < stop {
        let Some(s) = run_point(source, pos, CssRun::Name) else {
            return 0;
        };
        key = extend(key, ascii_lower(s.value));
        if key == 0 {
            return 0;
        }
        pos = s.next;
    }
    if pos == stop { key } else { 0 }
}

fn lookup(table: &[(u128, CssPseudo)], key: u128) -> Option<CssPseudo> {
    let mut low = 0;
    let mut high = table.len();
    while low < high {
        let mid = low + (high - low) / 2;
        let (word, role) = table[mid];
        if word == key {
            return Some(role);
        }
        if key < word {
            high = mid;
        } else {
            low = mid + 1;
        }
    }
    None
}

#[must_use]
pub fn pseudo_role(source: &[u8], start: usize, stop: usize) -> Option<CssPseudo> {
    lookup(&PSEUDOS, name_key(source, start, stop))
}

#[cfg(test)]
mod tests {
    use super::pseudos::NAMES;
    use super::{CssPseudo as P, PSEUDOS, extend, lookup, name_key, pseudo_role};
    use alloc::format;

    fn role(text: &str) -> Option<P> {
        pseudo_role(text.as_bytes(), 0, text.len())
    }

    #[test]
    fn every_fixed_spelling_and_escaped_initial() {
        assert_eq!(NAMES.len(), 77);
        for (name, expected) in NAMES {
            let (first, rest) = name.as_bytes().split_first().unwrap();
            let tail = core::str::from_utf8(rest).unwrap();
            assert!(role(name) == Some(expected), "{name}");
            assert!(role(&name.to_ascii_uppercase()) == Some(expected), "{name}");
            let escaped = format!("\\{first:06x}\r\n{tail}");
            assert!(role(&escaped) == Some(expected), "{escaped}");
            assert!(role(&format!("{name}-")).is_none(), "{name}");
        }
    }

    #[test]
    fn distinguish_names_before_context_checks() {
        assert!(role("BEFORE") == Some(P::Generated));
        assert!(role("first-letter") == Some(P::FirstLetter));
        assert!(role("FIRST-line") == Some(P::FirstLine));
        assert!(role("nth-child") == Some(P::NthChild));
        assert!(role("nth-last-of-type") == Some(P::NthType));
        assert!(role("current") == Some(P::Current));
        assert!(role("-webkit-autofill") == Some(P::Ordinary));
        assert!(role("-webkit-other").is_none());
    }

    #[test]
    fn require_exact_name_span() {
        let src = b":H\\61 S(";
        assert!(pseudo_role(src, 1, 7) == Some(P::Relational));
        assert!(pseudo_role(src, 1, 8).is_none());
        assert!(pseudo_role(src, 0, 7).is_none());
        assert!(pseudo_role(src, 7, 1).is_none());
        assert!(pseudo_role(src, 1, usize::MAX).is_none());
        assert!(pseudo_role(b"i\\73 ", 0, 4).is_none());
        assert!(role("i\\73 ") == Some(P::Forgiving));
        assert!(role("lin\u{212A}").is_none());
        assert!(pseudo_role(b"\xffis", 0, 3).is_none());
        assert!(role("abcdefghijklmnopqrstuvwxyz").is_none());
    }

    #[test]
    fn packed_boundaries_and_gaps() {
        assert_eq!(extend(0, 97), 0);
        assert_eq!(extend(1 << 123, 45), 0);
        assert_eq!(extend((1 << 123) - 1, 122), u128::MAX - 5);
        assert_eq!(name_key(&[b'a'; 26], 0, 26), 0);
        let mut previous = 0;
        for (key, role) in PSEUDOS {
            assert!(previous < key);
            assert!(lookup(&PSEUDOS, key) == Some(role));
            if previous + 1 < key {
                assert!(lookup(&PSEUDOS, previous + 1).is_none());
                assert!(lookup(&PSEUDOS, key - 1).is_none());
            }
            previous = key;
        }
        assert!(lookup(&PSEUDOS, u128::MAX).is_none());
    }
}
