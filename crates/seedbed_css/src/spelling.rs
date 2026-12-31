use crate::CssRun;
use crate::run::run_point;

pub(crate) fn ascii_lower(c: u32) -> u32 {
    if matches!(c, 65..=90) { c + 32 } else { c }
}

#[must_use]
pub fn name_matches(source: &[u8], mut pos: usize, stop: usize, lowercase: &[u8]) -> bool {
    let mut i = 0;
    while i < lowercase.len() {
        if pos >= stop {
            return false;
        }
        let Some(s) = run_point(source, pos, CssRun::Name) else {
            return false;
        };
        if ascii_lower(s.value) != u32::from(lowercase[i]) {
            return false;
        }
        pos = s.next;
        i += 1;
    }
    pos == stop
}

#[cfg(test)]
mod tests {
    use super::{ascii_lower, name_matches};

    #[test]
    fn fold_only_ascii_uppercase() {
        for b in 0..=u8::MAX {
            assert_eq!(ascii_lower(u32::from(b)), u32::from(b.to_ascii_lowercase()));
        }
        assert_eq!(ascii_lower(0x212A), 0x212A);
        assert!(!name_matches("\u{212A}".as_bytes(), 0, 3, b"k"));
        assert!(!name_matches(b"\xff", 0, 1, b"\xff"));
    }

    #[test]
    fn compare_the_entire_decoded_name() {
        for text in [
            "url",
            "URL",
            "U\\72 l",
            "u\\000052\r\nL",
            "\\uRl",
            "\\75\\72\\6c",
        ] {
            assert!(name_matches(text.as_bytes(), 0, text.len(), b"url"));
        }
        assert!(name_matches(b"!\\69 mPorTANT;", 1, 13, b"important"));
        assert!(!name_matches(b"urls", 0, 4, b"url"));
        assert!(!name_matches(b"u\\72 l", 0, 4, b"ur"));
        assert!(!name_matches(b"u\\\nl", 0, 4, b"u\nl"));
        assert!(!name_matches(b"u(r", 0, 3, b"u(r"));
        assert!(!name_matches(b"url", 3, 0, b"url"));
        assert!(!name_matches(b"", 0, usize::MAX, b"url"));
        assert!(name_matches(b"", 0, 0, b""));
    }
}
