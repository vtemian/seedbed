use crate::escape::whitespace;
use crate::identifier::{peek, valid_escape};
use crate::{CssKind, CssRun, Scalar, read_escaped, run_end};

fn forbidden_url(c: u32) -> bool {
    matches!(c, 1..=8 | 11 | 14..=31 | 34 | 39 | 40 | 92 | 127)
}

fn url_item(source: &[u8], s: Scalar) -> (bool, usize) {
    if whitespace(s.value) {
        let stop = run_end(source, s.next, CssRun::Spaces);
        let c = peek(source, stop).value;
        (c != 0 && c != 41, stop)
    } else if valid_escape(source, s) {
        (false, read_escaped(source, s.next).next)
    } else {
        (forbidden_url(s.value), s.next)
    }
}

fn url_tail(source: &[u8], mut pos: usize) -> (bool, usize) {
    let mut bad = false;
    loop {
        let s = peek(source, pos);
        if s.value == 0 {
            return (bad, pos);
        }
        if s.value == 41 {
            return (bad, s.next);
        }
        let (invalid, next) = url_item(source, s);
        bad |= invalid;
        pos = next;
    }
}

#[must_use]
pub fn unquoted_url(source: &[u8], pos: usize) -> (CssKind, usize) {
    let (bad, stop) = url_tail(source, pos);
    let kind = if bad { CssKind::BadUrl } else { CssKind::Url };
    (kind, stop)
}

#[cfg(test)]
mod tests {
    use super::{CssKind, unquoted_url};

    fn check(source: &[u8], kind: CssKind, stop: usize) {
        let (actual, next) = unquoted_url(source, 1);
        assert!(actual == kind, "{source:?}");
        assert_eq!(next, stop, "{source:?}");
    }

    #[test]
    fn consume_a_close_or_finish_at_eof() {
        check(b"()!", CssKind::Url, 2);
        check(b"(a\\)b)!", CssKind::Url, 6);
        check(b"(a\\29\r\nb\t )!", CssKind::Url, 11);
        check(b"(\\(\\\"\0\xff)", CssKind::Url, 8);
        check(b"(a\r\n", CssKind::Url, 4);
        check(b"(\\", CssKind::Url, 2);
        assert_eq!(unquoted_url(b"", usize::MAX).1, usize::MAX);
    }

    #[test]
    fn recover_through_escapes() {
        check(b"(a b\\)c)!", CssKind::BadUrl, 8);
        check(b"(x\\\r\n)", CssKind::BadUrl, 6);
        check(b"(x'\\29 )!", CssKind::BadUrl, 8);
        check(b"(x\"\\", CssKind::BadUrl, 4);
        for c in (1..=8).chain([11, 34, 39, 40, 127]).chain(14..=31) {
            check(&[40, 97, c, 41, 98], CssKind::BadUrl, 4);
        }
    }
}
