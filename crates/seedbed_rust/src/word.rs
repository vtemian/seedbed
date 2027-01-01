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

#[cfg(test)]
mod tests {
    use super::{ascii_word_byte, ascii_word_end};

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
}
