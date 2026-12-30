use crate::{CssKind, Token};

fn pair_at(source: &[u8], pos: usize, a: u8, b: u8) -> bool {
    if pos >= source.len() || source.len() - pos < 2 {
        return false;
    }
    source[pos] == a && source[pos + 1] == b
}

fn comment_end(source: &[u8], mut pos: usize) -> usize {
    while pos < source.len() {
        if pair_at(source, pos, b'*', b'/') {
            return pos + 2;
        }
        pos += 1;
    }
    pos
}

#[must_use]
pub fn comment_token(source: &[u8], start: usize) -> Option<Token> {
    if !pair_at(source, start, b'/', b'*') {
        return None;
    }
    Some(Token {
        kind: CssKind::Comment,
        start,
        stop: comment_end(source, start + 2),
    })
}

#[cfg(test)]
mod tests {
    use super::{CssKind, comment_token};

    fn check(source: &[u8], start: usize, stop: usize) {
        let token = comment_token(source, start);
        assert!(token.is_some_and(|t| t.kind == CssKind::Comment));
        assert_eq!(token.map(|t| (t.start, t.stop)), Some((start, stop)));
    }

    #[test]
    fn first_closing_pair_wins() {
        check(b"/**//**/", 0, 4);
        check(b"/*/**/*/", 0, 6);
        check(b".\\/* ***/x", 2, 9);
        check(b"/*\0\xff\r\n*/ ", 0, 8);
        check(b"/*\\*/", 0, 5);
    }

    #[test]
    fn incomplete_comments_keep_every_byte() {
        for text in ["/*", "/*/", "/**", "/*\r\n*", "/*🌱"] {
            check(text.as_bytes(), 0, text.len());
        }
        assert!(comment_token(b"/", 0).is_none());
        assert!(comment_token(b"//", 0).is_none());
        assert!(comment_token(b"/*", usize::MAX).is_none());
    }
}
