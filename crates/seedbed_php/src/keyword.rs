use crate::keywords::KEYWORDS;

fn lower(b: u8) -> u8 {
    match b {
        b'A'..=b'Z' => b + 32,
        _ => b,
    }
}

pub(crate) fn starts_word(source: &[u8], mut pos: usize, word: &[u8]) -> bool {
    let mut i = 0;
    while i < word.len() {
        if pos >= source.len() || lower(source[pos]) != word[i] {
            return false;
        }
        pos += 1;
        i += 1;
    }
    true
}

#[must_use]
pub fn after_visibility(source: &[u8], pos: usize, kind: u16) -> (u16, usize) {
    if matches!(kind, 324..=326) && starts_word(source, pos, b"(set)") {
        (kind + 3, pos + 5)
    } else {
        (kind, pos)
    }
}

fn pack(text: &[u8]) -> u128 {
    let mut key = 1;
    let mut i = text.len();
    while i > 0 {
        i -= 1;
        key = 256 * key + u128::from(lower(text[i]));
    }
    key
}

fn lookup(table: &[(u128, u16)], key: u128) -> u16 {
    let mut low = 0;
    let mut high = table.len();
    while low < high {
        let mid = low + (high - low) / 2;
        let (word, token) = table[mid];
        if word == key {
            return token;
        }
        if key < word {
            high = mid;
        } else {
            low = mid + 1;
        }
    }
    262
}

#[must_use]
pub fn keyword_candidate(text: &[u8]) -> u16 {
    if text.len() < 2 || text.len() > 15 {
        return 262;
    }
    lookup(&KEYWORDS, pack(text))
}

#[cfg(test)]
mod tests {
    use super::{KEYWORDS, after_visibility, keyword_candidate, lookup, lower, pack, starts_word};

    #[test]
    fn folded_prefix() {
        assert!(starts_word(b"", usize::MAX, b""));
        assert!(!starts_word(b"x", usize::MAX, b"x"));
        assert!(starts_word(b":iMPLEMENTS\xff", 1, b"implements"));
        assert!(!starts_word(b":extend", 1, b"extends"));
        for b in u8::MIN..=u8::MAX {
            assert!(starts_word(&[b], 0, &[b.to_ascii_lowercase()]));
        }
    }

    fn expected_visibility(kind: u16, text: &[u8]) -> (u16, usize) {
        if text.eq_ignore_ascii_case(b"(set)") {
            (kind + 3, 5)
        } else {
            (kind, 0)
        }
    }

    fn check_suffix_bytes(kind: u16) {
        let word = *b"(set)";
        for i in 0..word.len() {
            for b in u8::MIN..=u8::MAX {
                let mut text = word;
                text[i] = b;
                let expected = expected_visibility(kind, &text);
                assert_eq!(after_visibility(&text, 0, kind), expected);
            }
        }
    }

    #[test]
    fn exact_visibility_suffix() {
        let word = *b"(set)";
        for kind in 324..=326 {
            check_suffix_bytes(kind);
            assert_eq!(after_visibility(b" (SEt)x", 1, kind), (kind + 3, 6));
            assert_eq!(after_visibility(b" (set)", 0, kind), (kind, 0));
            assert_eq!(after_visibility(b"(set", 0, kind), (kind, 0));
            assert_eq!(
                after_visibility(&word, usize::MAX, kind),
                (kind, usize::MAX)
            );
        }
        for kind in [0, 262, 323, 327, 330, u16::MAX] {
            assert_eq!(after_visibility(&word, 0, kind), (kind, 0));
        }
    }

    #[test]
    fn case_and_width() {
        for b in u8::MIN..=u8::MAX {
            assert_eq!(lower(b), b.to_ascii_lowercase());
        }
        assert_eq!(keyword_candidate(b"DiE"), 286);
        assert_eq!(keyword_candidate(b"__HaLt_CoMpIlEr"), 335);
        assert_eq!(keyword_candidate(b"__halt_compiler_"), 262);
        assert_eq!(keyword_candidate(b"iF\0"), 262);
        assert_eq!(keyword_candidate(b"\0if"), 262);
        assert_eq!(keyword_candidate(b"\x7f_dir__"), 262);
        assert_eq!(keyword_candidate(b""), 262);
        assert_eq!(keyword_candidate(b"i"), 262);
        assert_eq!(pack(&[255; 15]), (1 << 121) - 1);
    }

    #[test]
    fn every_entry_and_gap() {
        let mut previous = 0;
        for (k, token) in KEYWORDS {
            assert!(previous < k);
            assert_eq!(lookup(&KEYWORDS, k), token);
            if previous + 1 < k {
                assert_eq!(lookup(&KEYWORDS, previous + 1), 262);
                assert_eq!(lookup(&KEYWORDS, k - 1), 262);
            }
            previous = k;
        }
        assert_eq!(lookup(&KEYWORDS, previous + 1), 262);
        assert_eq!(lookup(&KEYWORDS, u128::MAX), 262);
    }

    #[test]
    fn grammar_spellings() {
        let mut count = 0;
        for row in include_str!("../grammar/symbols.tsv").lines().skip(1) {
            let mut fields = row.split('\t');
            let spelling = fields.nth(2).unwrap().trim_matches(['"', '\'']);
            let Ok(token @ (272..=281 | 283..=326 | 330..=354)) =
                fields.next().unwrap().parse::<u16>()
            else {
                continue;
            };
            assert_eq!(keyword_candidate(spelling.as_bytes()), token);
            assert_eq!(
                keyword_candidate(spelling.to_ascii_uppercase().as_bytes()),
                token
            );
            let mut extended = spelling.as_bytes().to_vec();
            extended.push(255);
            assert_eq!(keyword_candidate(&extended), 262);
            count += 1;
        }
        assert_eq!(count + 1, KEYWORDS.len());
    }
}
