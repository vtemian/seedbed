use crate::identifier::peek;
use crate::{CssKind, Token};

#[must_use]
pub fn marker_token(source: &[u8], start: usize) -> Option<Token> {
    let a = peek(source, start);
    if a.value == 0xFEFF {
        if start == 0 {
            return Some(Token {
                kind: CssKind::Bom,
                start,
                stop: a.next,
            });
        }
    } else if a.value == 60 {
        let b = peek(source, a.next);
        let c = peek(source, b.next);
        let d = peek(source, c.next);
        if b.value == 33 && c.value == 45 && d.value == 45 {
            return Some(Token {
                kind: CssKind::Cdo,
                start,
                stop: d.next,
            });
        }
    } else if a.value == 45 {
        let b = peek(source, a.next);
        let c = peek(source, b.next);
        if b.value == 45 && c.value == 62 {
            return Some(Token {
                kind: CssKind::Cdc,
                start,
                stop: c.next,
            });
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::{CssKind, marker_token};

    #[test]
    fn marker_boundaries() {
        let source = b"\xef\xbb\xbf<!-- -->\xef\xbb\xbf";
        for (start, stop, kind) in [
            (0, 3, CssKind::Bom),
            (3, 7, CssKind::Cdo),
            (8, 11, CssKind::Cdc),
        ] {
            let token = marker_token(source, start);
            assert!(token.is_some_and(|t| t.kind == kind && (t.start, t.stop) == (start, stop)));
            for end in start..stop {
                assert!(marker_token(&source[..end], start).is_none());
            }
        }
        assert!(marker_token(source, 11).is_none());
        assert!(marker_token(source, usize::MAX).is_none());
    }

    #[test]
    fn reject_near_misses() {
        for text in ["---", "--->", "<! -", "<!\\-", "<!—", "\u{fffd}"] {
            assert!(marker_token(text.as_bytes(), 0).is_none());
        }
        assert!(marker_token(b"\xef\xbb\xff", 0).is_none());
    }
}
