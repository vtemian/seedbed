use crate::{block::after_pair, decode_at, line::after_byte, xid_continue, xid_start};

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

fn reserved_raw_name(name: &[u8]) -> bool {
    let wildcard: &[u8] = b"_";
    let root: &[u8] = b"crate";
    let value: &[u8] = b"self";
    let ty: &[u8] = b"Self";
    let parent: &[u8] = b"super";
    name == wildcard || name == root || name == value || name == ty || name == parent
}

#[inline]
pub fn raw_identifier(src: &[u8], pos: usize) -> Result<Option<usize>, usize> {
    if pos > src.len() || src.len() - pos < 2 {
        return Ok(None);
    }
    let start = pos + 2;
    let prefix: &[u8] = b"r#";
    if &src[pos..start] != prefix {
        return Ok(None);
    }
    let stop = identifier_or_keyword_end(src, start);
    let name = &src[start..stop];
    if stop == start {
        return Ok(None);
    }
    if reserved_raw_name(name) {
        return Err(stop);
    }
    Ok(Some(stop))
}

pub enum LifetimeError {
    UnknownPrefix(usize),
    ReservedRaw(usize),
    QuotedRaw(usize),
}

pub fn raw_lifetime(src: &[u8], pos: usize) -> Result<Option<usize>, LifetimeError> {
    let Some(hash) = after_pair(src, pos, b'\'', b'r') else {
        return Ok(None);
    };
    let Some(start) = after_byte(src, hash, b'#') else {
        return Ok(None);
    };
    let stop = identifier_or_keyword_end(src, start);
    if stop == start {
        return Err(LifetimeError::UnknownPrefix(hash));
    }
    if let Some(end) = after_byte(src, stop, b'\'') {
        return Err(LifetimeError::QuotedRaw(end));
    }
    if reserved_raw_name(&src[start..stop]) {
        return Err(LifetimeError::ReservedRaw(stop));
    }
    Ok(Some(stop))
}

#[cfg(test)]
mod tests {
    use super::LifetimeError::{QuotedRaw, ReservedRaw, UnknownPrefix};
    use super::{
        ascii_word_byte, ascii_word_end, identifier_or_keyword_end, identifier_step,
        raw_identifier, raw_lifetime, reserved_raw_name,
    };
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

    #[test]
    fn reserved_only_at_word_end() {
        for name in ["_", "crate", "self", "Self", "super"] {
            assert!(reserved_raw_name(name.as_bytes()));
            let src = alloc::format!("/r#{name}");
            for tail in ["", "!", "#", "😀"] {
                let text = alloc::format!("{src}{tail}");
                assert_eq!(raw_identifier(text.as_bytes(), 1), Err(src.len()));
            }
            for part in ["_", "0", "π", "\u{301}", "\u{200c}", "𐐀"] {
                let text = alloc::format!("{src}{part} ");
                assert_eq!(raw_identifier(text.as_bytes(), 1), Ok(Some(text.len() - 1)));
            }
        }
    }

    #[test]
    fn raw_prefix_pairs_at_offset() {
        for pair in u16::MIN..=u16::MAX {
            let [a, b] = pair.to_be_bytes();
            let found = raw_identifier(&[0, a, b, b'x'], 1);
            assert_eq!(found, Ok(([a, b] == *b"r#").then_some(4)));
        }
        let src = b"/r#";
        for pos in 1..=src.len() + 1 {
            assert_eq!(raw_identifier(src, pos), Ok(None));
        }
    }

    #[test]
    fn raw_identifier_boundaries() {
        for name in [
            "fn",
            "gen",
            "union",
            "true",
            "SELF",
            "λ9",
            "𐐀a",
            "cafe\u{301}",
        ] {
            assert!(!reserved_raw_name(name.as_bytes()));
            let src = alloc::format!("λr#{name}#");
            assert_eq!(raw_identifier(src.as_bytes(), 2), Ok(Some(src.len() - 1)));
        }
        for src in ["", "r", "R#name", "r#", "r#9", "r##foo", "r#\"x\"#", "r#😀"] {
            assert_eq!(raw_identifier(src.as_bytes(), 0), Ok(None));
        }
        assert_eq!(raw_identifier(b"r#\xff", 0), Ok(None));
        assert_eq!(raw_identifier(b"r#x\xc2", 0), Ok(Some(3)));
        assert_eq!(raw_identifier(b"r#_9", usize::MAX), Ok(None));
    }

    #[test]
    fn raw_lifetime_cut_and_quotes() {
        for src in ["", "'", "'r", "'r'", "'R#x", "r#x", "'a", "'a'"] {
            assert!(matches!(raw_lifetime(src.as_bytes(), 0), Ok(None)));
        }
        assert!(matches!(raw_lifetime(b"'r#x", usize::MAX), Ok(None)));
        for tail in ["", "9", " ", "'", "#x", "\"x\"#", "\u{301}", "😀"] {
            let src = alloc::format!("λ'r#{tail}");
            assert!(matches!(
                raw_lifetime(src.as_bytes(), 2),
                Err(UnknownPrefix(4))
            ));
        }
        assert!(matches!(raw_lifetime(b"'r#\xff", 0), Err(UnknownPrefix(2))));
        for name in ["_", "self", "Self", "crate", "super", "x", "π", "fn"] {
            let src = alloc::format!("λ'r#{name}'a");
            let result = raw_lifetime(src.as_bytes(), 2);
            assert!(matches!(result, Err(QuotedRaw(end)) if end == src.len() - 1));
        }
    }

    #[test]
    fn raw_lifetime_names() {
        assert!(matches!(raw_lifetime(b"'r#fn", 0), Ok(Some(5))));
        assert!(matches!(raw_lifetime(b"'r#self:", 0), Err(ReservedRaw(7))));
        for name in ["_", "self", "Self", "crate", "super"] {
            let src = alloc::format!("'r#{name}");
            assert!(
                matches!(raw_lifetime(src.as_bytes(), 0), Err(ReservedRaw(n)) if n == src.len())
            );
            for part in ["0", "_", "\u{301}", "π", "\u{200d}", "𐐀"] {
                let text = alloc::format!("{src}{part}:");
                assert!(
                    matches!(raw_lifetime(text.as_bytes(), 0), Ok(Some(n)) if n == text.len() - 1)
                );
            }
        }
        for name in [
            "fn",
            "true",
            "gen",
            "union",
            "static",
            "λ9",
            "cafe\u{301}",
            "𐐀",
        ] {
            let src = alloc::format!("λ'r#{name}#");
            assert!(matches!(raw_lifetime(src.as_bytes(), 2), Ok(Some(n)) if n == src.len() - 1));
        }
        assert!(matches!(raw_lifetime(b"'r#z\xc2", 0), Ok(Some(4))));
    }
}
