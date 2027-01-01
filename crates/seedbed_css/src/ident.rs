use crate::identifier::peek;
use crate::quoted::is_quote;
use crate::run::run_point;
use crate::{CssKind, CssRun, Token, name_matches, run_end, starts_identifier, unquoted_url};

fn url_form(source: &[u8], start: usize, mut pos: usize) -> Token {
    let mut last = pos;
    while let Some(s) = run_point(source, pos, CssRun::Spaces) {
        last = pos;
        pos = s.next;
    }
    if is_quote(peek(source, pos).value) {
        return Token {
            kind: CssKind::Function,
            start,
            stop: last,
        };
    }
    let (kind, stop) = unquoted_url(source, pos);
    Token { kind, start, stop }
}

#[must_use]
pub fn ident_like(source: &[u8], start: usize) -> Option<Token> {
    if !starts_identifier(source, start) {
        return None;
    }
    let stop = run_end(source, start, CssRun::Name);
    let s = peek(source, stop);
    if s.value == 40 {
        if name_matches(source, start, stop, b"url") {
            return Some(url_form(source, start, s.next));
        }
        return Some(Token {
            kind: CssKind::Function,
            start,
            stop: s.next,
        });
    }
    Some(Token {
        kind: CssKind::Ident,
        start,
        stop,
    })
}

#[cfg(test)]
mod tests {
    use super::{CssKind, ident_like};

    fn check(text: &[u8], kind: CssKind, stop: usize) {
        let token = ident_like(text, 0);
        assert!(token.is_some_and(|t| t.kind == kind), "{text:?}");
        assert_eq!(token.map(|t| (t.start, t.stop)), Some((0, stop)));
    }

    #[test]
    fn names_and_functions() {
        check(b"--x:", CssKind::Ident, 3);
        check(b"url\\(x)", CssKind::Ident, 6);
        check(b"ur\\6c  (a)", CssKind::Ident, 6);
        check(b"\xff(", CssKind::Function, 2);
        check(b"urls( ", CssKind::Function, 5);
        assert!(ident_like(b"-2", 0).is_none());
        assert!(ident_like(b"foo", usize::MAX).is_none());
    }

    #[test]
    fn url_boundaries() {
        check(b"ur\\6c (a)", CssKind::Url, 9);
        check(b"U\\72 L(a\\)b)!", CssKind::Url, 12);
        check(b"url(a\\20 b)", CssKind::Url, 11);
        check(b"url(a\\20  b)", CssKind::BadUrl, 12);
        check(b"url(/**/\"x\")", CssKind::BadUrl, 12);
        check(b"url( \r\n\"x\")", CssKind::Function, 5);
        check(b"url(\r\n  'x')", CssKind::Function, 7);
        check(b"url( 'x')", CssKind::Function, 4);
        check(b"url(\"", CssKind::Function, 4);
        check(b"url(  ", CssKind::Url, 6);
    }
}
