use crate::escape::whitespace;
use crate::identifier::peek;
use crate::{CssRun, run_end};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CssKind {
    Bom,
    Whitespace,
    Comment,
    Ident,
    Function,
    AtKeyword,
    Hash,
    IdHash,
    String,
    BadString,
    Url,
    BadUrl,
    Delim,
    Number,
    Percentage,
    Dimension,
    Cdo,
    Cdc,
    Colon,
    Semicolon,
    Comma,
    OpenParen,
    CloseParen,
    OpenBracket,
    CloseBracket,
    OpenBrace,
    CloseBrace,
    Eof,
}

#[derive(Clone, Copy)]
pub struct Token {
    pub kind: CssKind,
    pub start: usize,
    pub stop: usize,
}

fn punctuation(c: u32) -> CssKind {
    match c {
        40 => CssKind::OpenParen,
        41 => CssKind::CloseParen,
        91 => CssKind::OpenBracket,
        93 => CssKind::CloseBracket,
        123 => CssKind::OpenBrace,
        125 => CssKind::CloseBrace,
        58 => CssKind::Colon,
        59 => CssKind::Semicolon,
        44 => CssKind::Comma,
        _ => CssKind::Delim,
    }
}

#[must_use]
pub fn fallback_token(source: &[u8], start: usize) -> Token {
    let first = peek(source, start);
    if first.value == 0 {
        return Token {
            kind: CssKind::Eof,
            start: source.len(),
            stop: source.len(),
        };
    }
    if whitespace(first.value) {
        return Token {
            kind: CssKind::Whitespace,
            start,
            stop: run_end(source, first.next, CssRun::Spaces),
        };
    }
    Token {
        kind: punctuation(first.value),
        start,
        stop: first.next,
    }
}

#[cfg(test)]
mod tests {
    use super::{CssKind, fallback_token};

    fn check(source: &[u8], pos: usize, kind: CssKind, start: usize, stop: usize) {
        let t = fallback_token(source, pos);
        assert!(t.kind == kind);
        assert_eq!((t.start, t.stop), (start, stop));
    }

    #[test]
    fn punctuation_and_delimiters() {
        let source = b"()[]{}:;,.!";
        let kinds = [
            CssKind::OpenParen,
            CssKind::CloseParen,
            CssKind::OpenBracket,
            CssKind::CloseBracket,
            CssKind::OpenBrace,
            CssKind::CloseBrace,
            CssKind::Colon,
            CssKind::Semicolon,
            CssKind::Comma,
            CssKind::Delim,
            CssKind::Delim,
        ];
        for (i, kind) in kinds.into_iter().enumerate() {
            check(source, i, kind, i, i + 1);
        }
    }

    #[test]
    fn raw_boundaries_and_eof() {
        check(b".\r\n\t\x0c !", 1, CssKind::Whitespace, 1, 6);
        check(b".\xc2\xa0", 1, CssKind::Delim, 1, 3);
        check(b"\x0b", 0, CssKind::Delim, 0, 1);
        check(b"\0", 0, CssKind::Delim, 0, 1);
        check(b"\xff", 0, CssKind::Delim, 0, 1);
        check(b"", 0, CssKind::Eof, 0, 0);
        check(b"\0", usize::MAX, CssKind::Eof, 1, 1);
    }
}
