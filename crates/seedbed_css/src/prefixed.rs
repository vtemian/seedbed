use crate::identifier::peek;
use crate::{CssKind, CssRun, Token, run_end, starts_identifier};

#[must_use]
pub fn prefixed_token(source: &[u8], start: usize) -> Option<Token> {
    let first = peek(source, start);
    if first.value == 35 {
        let stop = run_end(source, first.next, CssRun::Name);
        if first.next < stop {
            let kind = if starts_identifier(source, first.next) {
                CssKind::IdHash
            } else {
                CssKind::Hash
            };
            return Some(Token { kind, start, stop });
        }
    } else if first.value == 64 && starts_identifier(source, first.next) {
        return Some(Token {
            kind: CssKind::AtKeyword,
            start,
            stop: run_end(source, first.next, CssRun::Name),
        });
    }
    None
}

#[cfg(test)]
mod tests {
    use super::{CssKind, prefixed_token};

    #[test]
    fn hash_flags_and_keywords() {
        for (text, kind, stop) in [
            (".#12", CssKind::Hash, 4),
            (".#-2", CssKind::Hash, 4),
            (".#-", CssKind::Hash, 3),
            (".#id(", CssKind::IdHash, 4),
            (".#\\31 2", CssKind::IdHash, 7),
            (".#\\", CssKind::IdHash, 3),
            (".@m!", CssKind::AtKeyword, 3),
            (".@--(", CssKind::AtKeyword, 4),
            (".@\\31 2", CssKind::AtKeyword, 7),
            (".@🌱", CssKind::AtKeyword, 6),
        ] {
            let token = prefixed_token(text.as_bytes(), 1);
            assert!(token.is_some_and(|t| t.kind == kind), "{text}");
            assert_eq!(token.map(|t| (t.start, t.stop)), Some((1, stop)), "{text}");
        }
        let token = prefixed_token(b"#\xff", 0);
        assert!(token.is_some_and(|t| t.kind == CssKind::IdHash && t.stop == 2));
    }

    #[test]
    fn leave_unmatched_prefixes_for_delimiters() {
        for text in [
            "@", "#", "#:", "@12", "@-2", "@-", "#\\\r\n", "@\\\x0c", "#\u{a0}",
        ] {
            assert!(prefixed_token(text.as_bytes(), 0).is_none());
        }
        assert!(prefixed_token(b"#id", usize::MAX).is_none());
    }
}
