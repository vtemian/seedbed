use crate::{Token, scan};
use alloc::vec::Vec;

#[must_use]
pub fn tokenize(source: &[u8]) -> Vec<Token> {
    let mut tokens = Vec::new();
    let mut pos = 0;
    loop {
        let token = scan(source, pos);
        tokens.push(token);
        if pos >= source.len() {
            return tokens;
        }
        pos = token.stop;
    }
}

#[cfg(test)]
mod tests {
    use super::{Vec, tokenize};
    use crate::{CssKind, scan};

    fn lossless(source: &[u8]) {
        let tokens = tokenize(source);
        let (end, body) = tokens.split_last().unwrap();
        let mut bytes = Vec::new();
        for token in body {
            let next = scan(source, bytes.len());
            assert!(next.kind == token.kind && token.kind != CssKind::Eof);
            assert_eq!(token.start, bytes.len());
            assert_eq!(token.stop, next.stop);
            assert!(token.start < token.stop);
            bytes.extend_from_slice(&source[token.start..token.stop]);
        }
        assert_eq!(bytes, source);
        assert!(end.kind == CssKind::Eof);
        assert_eq!((end.start, end.stop), (source.len(), source.len()));
    }

    #[test]
    fn all_prefixes_and_byte_pairs() {
        for source in [
            &b"\xef\xbb\xbf/*\xff*/\r\n.a\\31 {p:'\xf0\x9f\x8c\xb1';q:url(\x80 \0x);x:\xed\xa0\x80\\"[..],
            b"U\\72 L(a\\)b)url( 'x')url(a b\\)c)'x\r\n/*",
            b"@media(x){#a{--b:var(--x, -.2e3%) !important;&:hover{}}}",
        ] {
            for n in 0..=source.len() {
                lossless(&source[..n]);
            }
        }
        for pair in 0..=u16::MAX {
            lossless(&pair.to_be_bytes());
        }
    }

    #[test]
    fn recovery_resumes_at_the_next_byte() {
        let tokens = tokenize(b"\"x\r\nurl(a b\\)c);/*");
        let expected = [
            (CssKind::BadString, 0, 2),
            (CssKind::Whitespace, 2, 4),
            (CssKind::BadUrl, 4, 15),
            (CssKind::Semicolon, 15, 16),
            (CssKind::Comment, 16, 18),
            (CssKind::Eof, 18, 18),
        ];
        assert_eq!(tokens.len(), expected.len());
        for (t, (kind, start, stop)) in tokens.iter().zip(expected) {
            assert!(t.kind == kind);
            assert_eq!((t.start, t.stop), (start, stop));
        }
    }
}
