use crate::whitespace::space;
use crate::{Opening, closing_width, html_end, opening};

pub enum Kind {
    Html,
    OpenTag,
    EchoTag,
    CloseTag,
    Whitespace,
    Echo,
    Integer,
    Plus,
    Star,
    Semicolon,
    Eof,
}

pub struct Token {
    pub kind: Kind,
    pub stop: usize,
}

#[must_use]
pub fn next_outside(source: &[u8], pos: usize) -> Token {
    if pos >= source.len() {
        return Token {
            kind: Kind::Eof,
            stop: pos,
        };
    }
    match opening(source, pos) {
        Some((Opening::Php, width)) => Token {
            kind: Kind::OpenTag,
            stop: pos + width,
        },
        Some((Opening::Echo, width)) => Token {
            kind: Kind::EchoTag,
            stop: pos + width,
        },
        None => Token {
            kind: Kind::Html,
            stop: html_end(source, pos),
        },
    }
}

fn boundary(source: &[u8], pos: usize) -> bool {
    if pos >= source.len() {
        return true;
    }
    let b = source[pos];
    if space(b) || matches!(b, b'+' | b'*' | b';') {
        return true;
    }
    closing_width(source, pos).is_some()
}

fn letter(byte: u8, lower: u8) -> bool {
    byte | 32 == lower
}

fn echo_word(source: &[u8], pos: usize) -> bool {
    if pos >= source.len() || source.len() - pos < 4 {
        return false;
    }
    letter(source[pos], b'e')
        & letter(source[pos + 1], b'c')
        & letter(source[pos + 2], b'h')
        & letter(source[pos + 3], b'o')
}

#[must_use]
pub fn echo_keyword(source: &[u8], pos: usize) -> bool {
    echo_word(source, pos) && boundary(source, pos + 4)
}

#[cfg(test)]
mod tests {
    use super::{Kind, Token, echo_keyword, echo_word, next_outside};

    #[test]
    fn outside_tokens_end_at_exact_byte_offsets() {
        let src = b"A<?php echo 1 + 2 * 3; ?>B";
        let html = next_outside(src, 0);
        assert!(matches!(html.kind, Kind::Html));
        assert_eq!(html.stop, 1);
        let open = next_outside(src, html.stop);
        assert!(matches!(open.kind, Kind::OpenTag));
        assert_eq!(open.stop, 7);
        assert_eq!(next_outside(src, 25).stop, 26);
        let echo = next_outside(b"\0\xff<?=1?>", 2);
        assert!(matches!(echo.kind, Kind::EchoTag));
        assert_eq!(echo.stop, 5);
        for pos in [src.len(), usize::MAX] {
            let token = next_outside(src, pos);
            assert!(matches!(token.kind, Kind::Eof));
            assert_eq!(token.stop, pos);
        }
        assert!(size_of::<Token>() <= 2 * size_of::<usize>());
    }

    #[test]
    fn spelling_ignores_only_ascii_case() {
        for mask in 0u8..16 {
            let mut word = *b"echo";
            for (i, b) in word.iter_mut().enumerate() {
                *b ^= ((mask >> i) & 1) * 32;
            }
            assert!(echo_keyword(&word, 0));
        }
        for i in 0..4 {
            for b in u8::MIN..=u8::MAX {
                let mut word = *b"echo";
                word[i] = b;
                assert_eq!(echo_word(&word, 0), word.eq_ignore_ascii_case(b"echo"));
            }
            assert!(!echo_keyword(&b"echo"[..i], 0));
        }
        assert!(!echo_keyword(b"echo", usize::MAX));
    }

    #[test]
    fn fragment_boundary_after_echo() {
        for pair in u16::MIN..=u16::MAX {
            let [a, b] = pair.to_be_bytes();
            let source = [0, b'E', b'c', b'H', b'o', a, b];
            let expected = b" \t\r\n+*;".contains(&a) || [a, b] == *b"?>";
            assert_eq!(echo_keyword(&source, 1), expected);
        }
    }
}
