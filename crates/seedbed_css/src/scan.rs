use crate::identifier::peek;
use crate::quoted::is_quote;
use crate::run::digit;
use crate::{
    Token, comment_token, fallback_token, ident_like, marker_token, numeric_token, prefixed_token,
    string_token,
};

fn special_token(source: &[u8], start: usize, c: u32) -> Option<Token> {
    if c == 47 {
        comment_token(source, start)
    } else if is_quote(c) {
        string_token(source, start)
    } else if c == 35 || c == 64 {
        prefixed_token(source, start)
    } else if c == 45 || c == 60 || c == 0xFEFF {
        marker_token(source, start)
    } else {
        None
    }
}

fn numeric_lead(c: u32) -> bool {
    c == 43 || c == 45 || c == 46 || digit(c)
}

#[must_use]
pub fn scan(source: &[u8], start: usize) -> Token {
    let c = peek(source, start).value;
    if let Some(t) = special_token(source, start, c) {
        return t;
    }
    if numeric_lead(c)
        && let Some(t) = numeric_token(source, start)
    {
        return t;
    }
    match ident_like(source, start) {
        Some(t) => t,
        None => fallback_token(source, start),
    }
}

#[cfg(test)]
mod tests {
    use super::scan;
    use crate::CssKind;

    #[test]
    fn token_priority() {
        for (src, start, kind, stop) in [
            (&b"\xef\xbb\xbfa"[..], 0, CssKind::Bom, 3),
            (b" \xef\xbb\xbfa", 1, CssKind::Ident, 5),
            (b"<!--", 0, CssKind::Cdo, 4),
            (b"-->", 0, CssKind::Cdc, 3),
            (b"--->", 0, CssKind::Ident, 3),
            (b"-.5em", 0, CssKind::Dimension, 5),
            (b"-a(", 0, CssKind::Function, 3),
            (b"-.x", 0, CssKind::Delim, 1),
            (b"x+2%", 1, CssKind::Percentage, 4),
            (b"x.2", 1, CssKind::Number, 3),
            (b"@12", 0, CssKind::Delim, 1),
            (b"#12", 0, CssKind::Hash, 3),
            (b"@-->", 0, CssKind::AtKeyword, 3),
            (b"/*/", 0, CssKind::Comment, 3),
            (b"\"x\n", 0, CssKind::BadString, 2),
            (b"uRl(! a)", 0, CssKind::BadUrl, 8),
        ] {
            let t = scan(src, start);
            assert!(t.kind == kind, "{src:?}");
            assert_eq!((t.start, t.stop), (start, stop));
        }
    }

    #[test]
    fn progress_and_eof_for_all_byte_pairs() {
        for pair in 0..=u16::MAX {
            let bytes = pair.to_be_bytes();
            for start in 0..2 {
                let t = scan(&bytes, start);
                assert!(t.kind != CssKind::Eof);
                assert!(t.start == start && start < t.stop && t.stop <= 2);
            }
            for end in [2, usize::MAX] {
                let t = scan(&bytes, end);
                assert!(t.kind == CssKind::Eof && t.start == 2 && t.stop == 2);
            }
        }
    }
}
