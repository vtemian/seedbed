use crate::{decode_at, xid_continue, xid_start};

fn ascii_word_byte(byte: u8, first: bool) -> bool {
    match byte {
        b'_' | b'A'..=b'Z' | b'a'..=b'z' => true,
        b'0'..=b'9' => !first,
        _ => false,
    }
}

#[must_use]
pub fn ascii_word_end(src: &[u8], mut pos: usize) -> usize {
    let mut first = true;
    while pos < src.len() {
        if !ascii_word_byte(src[pos], first) {
            break;
        }
        first = false;
        pos += 1;
    }
    pos
}

fn identifier_step(src: &[u8], pos: usize, first: bool) -> Option<usize> {
    if pos >= src.len() {
        return None;
    }
    let byte = src[pos];
    if ascii_word_byte(byte, first) {
        return Some(pos + 1);
    }
    if byte < 128 {
        return None;
    }
    unicode_step(src, pos, first)
}

#[inline(never)]
fn unicode_step(src: &[u8], pos: usize, first: bool) -> Option<usize> {
    match decode_at(src, pos) {
        None => None,
        Some((code, width)) => {
            let accepted = if first {
                xid_start(code)
            } else {
                xid_continue(code)
            };
            if accepted { Some(pos + width) } else { None }
        }
    }
}

#[must_use]
pub fn identifier_or_keyword_end(src: &[u8], mut pos: usize) -> usize {
    let mut first = true;
    while let Some(next) = identifier_step(src, pos, first) {
        pos = next;
        first = false;
    }
    pos
}

#[cfg(test)]
mod tests {
    use super::{ascii_word_byte, ascii_word_end, identifier_or_keyword_end, identifier_step};
    use crate::{xid_continue, xid_start};

    #[test]
    fn every_ascii_word_pair() {
        for pair in u16::MIN..=u16::MAX {
            let src @ [a, b] = pair.to_be_bytes();
            let start = a.is_ascii_alphabetic() || a == b'_';
            let next = b.is_ascii_alphanumeric() || b == b'_';
            assert_eq!(ascii_word_byte(a, true), start);
            assert_eq!(ascii_word_byte(b, false), next);
            let width = if start { 1 + usize::from(next) } else { 0 };
            assert_eq!(ascii_word_end(&src, 0), width);
        }
    }

    #[test]
    fn ascii_word_boundaries() {
        let src = b"fn main() {_9name0}";
        assert_eq!(ascii_word_end(src, 0), 2);
        assert_eq!(ascii_word_end(src, 2), 2);
        assert_eq!(ascii_word_end(src, 3), 7);
        assert_eq!(ascii_word_end(src, 11), 18);
        assert_eq!(ascii_word_end(src, 12), 12);
        assert_eq!(ascii_word_end(src, src.len()), src.len());
        assert_eq!(ascii_word_end(src, usize::MAX), usize::MAX);
        assert_eq!(ascii_word_end(b"", 0), 0);
        assert_eq!(ascii_word_end(b"_", 0), 1);
        assert_eq!(ascii_word_end(b"r#fn", 0), 1);
        assert_eq!(ascii_word_end(b"a\0b", 0), 1);
        assert_eq!(ascii_word_end("aλ".as_bytes(), 0), 1);
        assert_eq!(ascii_word_end(b"a\xff", 0), 1);
        assert_eq!(ascii_word_end(&[b'a'; 8192], 0), 8192);
    }

    #[test]
    fn identifier_positions_for_every_scalar() {
        let mut bytes = [0; 5];
        for ch in char::MIN..=char::MAX {
            let stop = 1 + ch.encode_utf8(&mut bytes[1..]).len();
            let src = &bytes[..stop];
            let start = ch == '_' || xid_start(u32::from(ch));
            let part = xid_continue(u32::from(ch));
            assert_eq!(identifier_step(src, 1, true), start.then_some(stop));
            assert_eq!(identifier_step(src, 1, false), part.then_some(stop));
        }
    }

    #[test]
    fn maximal_identifier_or_keyword() {
        for word in [
            "_",
            "_1",
            "fn",
            "gen",
            "λ9a",
            "_𐐀\u{301}",
            "a\u{200C}b",
            "a\u{200D}b",
        ] {
            for suffix in ["", " ", "\r\n", "!", "#foo", "😀", "\u{feff}"] {
                let src = alloc::format!("/{word}{suffix}");
                assert_eq!(identifier_or_keyword_end(src.as_bytes(), 1), 1 + word.len());
            }
        }
        for src in ["", "9", "\u{301}", "\u{200C}", "\u{200D}", "😀"] {
            assert_eq!(identifier_or_keyword_end(src.as_bytes(), 0), 0);
        }
        assert_eq!(identifier_or_keyword_end(b"r#fn", 0), 1);
        assert_eq!(identifier_or_keyword_end(b"abc\xf0\x90\x80", 0), 3);
        assert_eq!(identifier_or_keyword_end("λ9".as_bytes(), 1), 1);
        assert_eq!(identifier_or_keyword_end(b"", usize::MAX), usize::MAX);
        assert_eq!(identifier_or_keyword_end(&[b'a'; 8192], 0), 8192);
    }
}
