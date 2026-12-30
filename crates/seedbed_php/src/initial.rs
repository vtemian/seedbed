use alloc::vec::Vec;

use crate::whitespace::space;
use crate::{Opening, closing_width, html_end, opening, read_byte, whitespace_end};

pub mod parser;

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

fn paired(source: &[u8], pos: usize, byte: u8) -> bool {
    let Some(next) = read_byte(source, pos) else {
        return false;
    };
    next == byte || next == b'='
}

#[expect(
    clippy::manual_is_ascii_check,
    reason = "Aeneas has no model for is_ascii_digit"
)]
fn digit(byte: u8) -> bool {
    matches!(byte, b'0'..=b'9')
}

#[must_use]
pub fn next_inside(source: &[u8], pos: usize) -> Option<Token> {
    if pos >= source.len() {
        return Some(Token {
            kind: Kind::Eof,
            stop: pos,
        });
    }
    if let Some(width) = closing_width(source, pos) {
        return Some(Token {
            kind: Kind::CloseTag,
            stop: pos + width,
        });
    }
    let b = source[pos];
    let stop = pos + 1;
    let kind = if b == b'+' {
        if paired(source, stop, b) {
            return None;
        }
        Kind::Plus
    } else if b == b'*' {
        if paired(source, stop, b) {
            return None;
        }
        Kind::Star
    } else if b == b';' {
        Kind::Semicolon
    } else if space(b) {
        return Some(Token {
            kind: Kind::Whitespace,
            stop: whitespace_end(source, pos),
        });
    } else if digit(b) && boundary(source, stop) {
        Kind::Integer
    } else if echo_keyword(source, pos) {
        return Some(Token {
            kind: Kind::Echo,
            stop: pos + 4,
        });
    } else {
        return None;
    };
    Some(Token { kind, stop })
}

fn next_token(source: &[u8], pos: usize, script: bool) -> Option<Token> {
    if script {
        next_inside(source, pos)
    } else {
        Some(next_outside(source, pos))
    }
}

fn script_after(kind: &Kind) -> bool {
    match kind {
        Kind::Html | Kind::CloseTag => false,
        Kind::OpenTag
        | Kind::EchoTag
        | Kind::Whitespace
        | Kind::Echo
        | Kind::Integer
        | Kind::Plus
        | Kind::Star
        | Kind::Semicolon
        | Kind::Eof => true,
    }
}

#[must_use]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub fn scan(source: &[u8]) -> Option<Vec<Token>> {
    let mut tokens = Vec::new();
    let mut pos = 0;
    let mut script = false;
    while pos < source.len() {
        let Some(token) = next_token(source, pos, script) else {
            return None;
        };
        pos = token.stop;
        script = script_after(&token.kind);
        tokens.push(token);
    }
    Some(tokens)
}

#[cfg(test)]
mod tests {
    use super::{Kind, Token, echo_keyword, echo_word, next_inside, next_outside, scan};

    fn check_scan(source: &[u8], kinds: &[u8], stops: &[usize]) {
        let tokens = scan(source).unwrap();
        assert_eq!(tokens.len(), kinds.len());
        assert_eq!(tokens.len(), stops.len());
        let mut pos = 0;
        for (i, t) in tokens.iter().enumerate() {
            let code = match t.kind {
                Kind::Html => b'h',
                Kind::OpenTag => b'<',
                Kind::EchoTag => b'=',
                Kind::CloseTag => b'>',
                Kind::Whitespace => b' ',
                Kind::Echo => b'e',
                Kind::Integer => b'n',
                Kind::Plus => b'+',
                Kind::Star => b'*',
                Kind::Semicolon => b';',
                Kind::Eof => b'$',
            };
            assert_eq!(code, kinds[i]);
            assert_eq!(t.stop, stops[i]);
            assert!(pos < t.stop);
            pos = t.stop;
        }
        assert_eq!(pos, source.len());
    }

    #[test]
    fn mixed_files() {
        check_scan(
            b"A<?php echo 1 + 2 * 3; ?>B",
            b"h<e n + n * n; >h",
            &[
                1, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26,
            ],
        );
        check_scan(
            b"A<?=1+2*3?>\r\nB",
            b"h=n+n*n>h",
            &[1, 4, 5, 6, 7, 8, 9, 13, 14],
        );
        check_scan(
            b"<?=1?>\r\n<?=2?>\n\r<?PHP",
            b"=n>=n>h<",
            &[3, 4, 8, 11, 12, 15, 16, 21],
        );
        check_scan(
            b"<?phpX<<?=0;?>\0<?php",
            b"h=n;>h<",
            &[7, 10, 11, 12, 14, 15, 20],
        );
        check_scan(b"", b"", &[]);
    }

    #[test]
    fn fragment_boundaries_are_lexical() {
        for source in [
            b"<?=1**2?>".as_slice(),
            b"<?=10?>",
            b"<?php echo1;",
            b"<?=1.0;",
        ] {
            assert!(scan(source).is_none());
        }
        check_scan(b"<?=1* *2?>", b"=n* *n>", &[3, 4, 5, 6, 7, 8, 10]);
        check_scan(b"<?=?>", b"=>", &[3, 5]);
    }

    #[test]
    fn script_lookahead() {
        for pair in u16::MIN..=u16::MAX {
            let [a, b] = pair.to_be_bytes();
            let token = next_inside(&[0, a, b], 1);
            match a {
                b'+' | b'*' => assert_eq!(token.is_some(), a != b && b != b'='),
                b'0'..=b'9' => assert_eq!(token.is_some(), b" \t\r\n+*;".contains(&b)),
                b';' => assert!(matches!(token.unwrap().kind, Kind::Semicolon)),
                b'?' if b == b'>' => assert_eq!(token.unwrap().stop, 3),
                b' ' | b'\t' | b'\r' | b'\n' => {
                    assert_eq!(
                        token.unwrap().stop,
                        2 + usize::from(b" \t\r\n".contains(&b))
                    );
                }
                _ => assert!(token.is_none()),
            }
        }
    }

    #[test]
    fn script_endpoints() {
        let src = b"_EcHo 1+2*3?>\r\n";
        let mut start = 1;
        for stop in [5, 6, 7, 8, 9, 10, 11, 15] {
            assert_eq!(next_inside(src, start).unwrap().stop, stop);
            start = stop;
        }
        for pos in [src.len(), usize::MAX] {
            let t = next_inside(src, pos).unwrap();
            assert!(matches!(t.kind, Kind::Eof));
            assert_eq!(t.stop, pos);
        }
    }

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
