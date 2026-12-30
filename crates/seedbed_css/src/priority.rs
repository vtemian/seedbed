use crate::identifier::peek;
use crate::{CssKind, Token, name_matches};

pub(crate) fn trivia(kind: CssKind) -> bool {
    matches!(kind, CssKind::Whitespace | CssKind::Comment | CssKind::Bom)
}

pub(crate) fn skip_trivia(tokens: &[Token], mut i: usize) -> usize {
    while i < tokens.len() && trivia(tokens[i].kind) {
        i += 1;
    }
    i
}

pub(crate) fn item_end(tokens: &[Token], i: usize) -> bool {
    i >= tokens.len()
        || matches!(
            tokens[i].kind,
            CssKind::Semicolon | CssKind::CloseBrace | CssKind::Eof
        )
}

fn bang(source: &[u8], t: Token) -> bool {
    matches!(t.kind, CssKind::Delim) && peek(source, t.start).value == 33
}

fn priority_word(source: &[u8], t: Token) -> bool {
    matches!(t.kind, CssKind::Ident) && name_matches(source, t.start, t.stop, b"important")
}

#[must_use]
pub fn is_important(source: &[u8], tokens: &[Token], i: usize) -> bool {
    if i >= tokens.len() || !bang(source, tokens[i]) {
        return false;
    }
    let word = skip_trivia(tokens, i + 1);
    word < tokens.len()
        && priority_word(source, tokens[word])
        && item_end(tokens, skip_trivia(tokens, word + 1))
}

#[cfg(test)]
mod tests {
    use super::{is_important, skip_trivia};
    use crate::tokenize;

    fn priority(source: &[u8]) -> bool {
        is_important(source, &tokenize(source), 0)
    }

    #[test]
    fn require_trailing_decoded_name() {
        assert!(priority(b"!important"));
        assert!(priority(b"! /**/ IMP\\4f RTANT /**/ ;"));
        assert!(priority(b"!\\69 mPorTANT\r\n}"));
        assert!(priority(b"!important/*"));
        assert!(!priority(b"!important()"));
        assert!(!priority(b"!important!"));
        assert!(!priority(b"!important)"));
        assert!(!priority(b"!import ant"));
        assert!(!priority(b"!imporTant\xff"));
        assert!(!priority(b"\\!important"));
        assert!(!priority(b"?important"));
        assert!(!priority(b"!"));
    }

    #[test]
    fn skip_trivia_without_requiring_eof() {
        let src = b"\xef\xbb\xbf/**/ !/**/IMPORTANT ";
        let ts = tokenize(src);
        assert_eq!(skip_trivia(&ts, 0), 3);
        assert!(is_important(src, &ts[..ts.len() - 1], 3));
        assert!(!is_important(src, &ts[..4], 3));
        assert!(!is_important(src, &ts, usize::MAX));
        assert!(!is_important(&[], &ts, 3));
    }
}
