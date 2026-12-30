use crate::identifier::peek;
use crate::{CssKind, Scalar, Token, read_escaped};

pub(crate) fn is_quote(c: u32) -> bool {
    matches!(c, 34 | 39)
}

fn string_next(source: &[u8], s: Scalar) -> usize {
    if s.value == 92 {
        read_escaped(source, s.next).next
    } else {
        s.next
    }
}

fn string_tail(source: &[u8], mut pos: usize, quote: u32) -> (CssKind, usize) {
    loop {
        let s = peek(source, pos);
        if s.value == 0 {
            return (CssKind::String, pos);
        }
        if s.value == quote {
            return (CssKind::String, s.next);
        }
        if s.value == 10 {
            return (CssKind::BadString, pos);
        }
        pos = string_next(source, s);
    }
}

#[must_use]
pub fn string_token(source: &[u8], start: usize) -> Option<Token> {
    let s = peek(source, start);
    if !is_quote(s.value) {
        return None;
    }
    let (kind, stop) = string_tail(source, s.next, s.value);
    Some(Token { kind, start, stop })
}

#[cfg(test)]
mod tests {
    use super::{CssKind, string_token};

    fn check(source: &[u8], kind: CssKind, stop: usize) {
        let token = string_token(source, 1);
        assert!(token.is_some_and(|t| t.kind == kind));
        assert_eq!(token.map(|t| (t.start, t.stop)), Some((1, stop)));
    }

    #[test]
    fn quotes_escapes_and_continuations() {
        check(b".'\"'a", CssKind::String, 4);
        check(b".\"\\\"\"!", CssKind::String, 5);
        check(b".'\\27\r\n'!", CssKind::String, 8);
        check(b".'\\\r\n\\\x0c\\\n'!", CssKind::String, 10);
        check(b".'\0\xff'!", CssKind::String, 5);
        assert!(string_token(b"\\'", 0).is_none());
        assert!(string_token(b"\"", usize::MAX).is_none());
    }

    #[test]
    fn recovery_leaves_the_newline_unconsumed() {
        for bytes in [&b".'x\r\n"[..], b".'x\r", b".'x\n", b".'x\x0c"] {
            check(bytes, CssKind::BadString, 3);
        }
        check(b".\"", CssKind::String, 2);
        check(b".'\\", CssKind::String, 3);
        check(b".'\\\n", CssKind::String, 4);
    }
}
