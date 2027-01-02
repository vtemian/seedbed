use crate::after_ampersand;
use crate::operators::{SINGLE, SLOTS};
use crate::tags::byte_is;

fn branch(a: u8, b: u8) -> (u16, u8, u16) {
    let index = (usize::from(a) * 64 + usize::from(b)) % 74;
    let (x, y, pair, third, triple) = SLOTS[index];
    if x == a && y == b {
        (pair, third, triple)
    } else {
        (0, 0, 0)
    }
}

fn compound(source: &[u8], pos: usize) -> Option<(u16, usize)> {
    if pos >= source.len() || source.len() - pos < 2 {
        return None;
    }
    let (pair, third, triple) = branch(source[pos], source[pos + 1]);
    if triple != 0 && byte_is(source, pos, 2, third) {
        return Some((triple, pos + 3));
    }
    if pair == 0 {
        None
    } else {
        Some((pair, pos + 2))
    }
}

#[must_use]
pub fn read_punctuation(source: &[u8], pos: usize) -> Option<(u16, usize)> {
    if pos >= source.len() {
        return None;
    }
    if let Some(hit) = compound(source, pos) {
        return Some(hit);
    }
    let kind = SINGLE[usize::from(source[pos])];
    if kind == 0 {
        return None;
    }
    let end = pos + 1;
    if kind == b'&' {
        Some((after_ampersand(source, end), end))
    } else {
        Some((u16::from(kind), end))
    }
}

#[cfg(test)]
mod tests {
    use super::{compound, read_punctuation};

    #[test]
    fn every_single_byte() {
        for b in u8::MIN..=u8::MAX {
            let expected = if b == b'&' {
                Some((410, 2))
            } else if b"!$%()*+,-./:;<=>?@[]^{}|~".contains(&b) {
                Some((u16::from(b), 2))
            } else {
                None
            };
            assert_eq!(read_punctuation(&[0, b], 1), expected);
        }
        assert_eq!(read_punctuation(b"", 0), None);
        assert_eq!(read_punctuation(b"=", 1), None);
        assert_eq!(read_punctuation(b"|>", usize::MAX), None);
    }

    #[test]
    fn every_pair_and_extension() {
        let pairs = [
            (b"#[", 355),
            (b"+=", 356),
            (b"-=", 357),
            (b"*=", 358),
            (b"/=", 359),
            (b".=", 360),
            (b"%=", 361),
            (b"&=", 362),
            (b"|=", 363),
            (b"^=", 364),
            (b"||", 368),
            (b"&&", 369),
            (b"==", 370),
            (b"!=", 371),
            (b"<>", 371),
            (b"<=", 374),
            (b">=", 375),
            (b"<<", 377),
            (b">>", 378),
            (b"++", 379),
            (b"--", 380),
            (b"->", 389),
            (b"=>", 391),
            (b"::", 402),
            (b"??", 405),
            (b"**", 406),
            (b"|>", 408),
        ];
        let triples = [
            (b"<<=", 365),
            (b">>=", 366),
            (b"??=", 367),
            (b"===", 372),
            (b"!==", 373),
            (b"<=>", 376),
            (b"?->", 390),
            (b"...", 404),
            (b"**=", 407),
        ];
        for key in u16::MIN..=u16::MAX {
            let bytes = key.to_be_bytes();
            let expected = pairs
                .iter()
                .find(|(p, _)| **p == bytes)
                .map(|(_, k)| (*k, 2));
            assert_eq!(compound(&bytes, 0), expected, "{bytes:?}");
        }
        for (text, kind) in triples {
            check_extension(*text, kind);
        }
    }

    fn check_extension([a, b, c]: [u8; 3], kind: u16) {
        let short = read_punctuation(&[0, a, b], 1);
        for byte in u8::MIN..=u8::MAX {
            let expected = if byte == c { Some((kind, 4)) } else { short };
            assert_eq!(read_punctuation(&[0, a, b, byte], 1), expected);
        }
    }

    #[test]
    fn priority_and_truncation() {
        assert_eq!(read_punctuation(b"&&$x", 0), Some((369, 2)));
        assert_eq!(read_punctuation(b"&=$x", 0), Some((362, 2)));
        assert_eq!(read_punctuation(b"& /*gap*/ ...", 0), Some((409, 1)));
        assert_eq!(read_punctuation(b"&\0$x", 0), Some((410, 1)));
        assert_eq!(read_punctuation(b"?-", 0), Some((63, 1)));
        assert_eq!(read_punctuation(b"?w>", 0), Some((63, 1)));
        assert_eq!(read_punctuation(b"\x89->", 0), None);
        assert_eq!(read_punctuation(b"..", 0), Some((46, 1)));
        assert_eq!(read_punctuation(b"<<<9", 0), Some((377, 2)));
    }
}
