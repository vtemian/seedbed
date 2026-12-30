use crate::priority::skip_trivia;
use crate::run::run_point;
use crate::{CssKind, CssRun, Token};

fn hyphen_end(source: &[u8], pos: usize) -> Option<usize> {
    match run_point(source, pos, CssRun::Name) {
        Some(s) if s.value == 45 => Some(s.next),
        Some(_) | None => None,
    }
}

fn custom_prefix(source: &[u8], name: Token) -> bool {
    let Some(next) = hyphen_end(source, name.start) else {
        return false;
    };
    match hyphen_end(source, next) {
        Some(stop) => stop <= name.stop,
        None => false,
    }
}

pub(crate) fn kind_at(tokens: &[Token], i: usize, k: CssKind) -> bool {
    i < tokens.len() && tokens[i].kind == k
}

#[must_use]
pub fn declaration_head(source: &[u8], tokens: &[Token], i: usize) -> Option<(usize, bool)> {
    if i >= tokens.len() {
        return None;
    }
    let name = tokens[i];
    if !matches!(name.kind, CssKind::Ident) {
        return None;
    }
    let colon = skip_trivia(tokens, i + 1);
    if kind_at(tokens, colon, CssKind::Colon) {
        return Some((colon, custom_prefix(source, name)));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::{custom_prefix, declaration_head};
    use crate::{Token, tokenize};

    fn head(src: &[u8]) -> Option<(usize, bool)> {
        declaration_head(src, &tokenize(src), 0)
    }

    #[test]
    fn find_colon_and_decode_prefix() {
        assert_eq!(head(b"--x:1"), Some((1, true)));
        assert_eq!(head(b"--:1"), Some((1, true)));
        assert_eq!(head(b"\\2d -v:1{}2"), Some((1, true)));
        assert_eq!(head(b"\\-\\-/**/ :"), Some((3, true)));
        assert_eq!(head(b"-\\00002D\r\nx:"), Some((1, true)));
        assert_eq!(head(b"-x:"), Some((1, false)));
        assert_eq!(head(b"-\\2dx:"), Some((1, true)));
        assert_eq!(head(b"-\\2da:"), Some((1, false)));
        assert_eq!(head(b"b:hover{}"), Some((1, false)));
        assert_eq!(head(b"@x:"), None);
        assert_eq!(head(b"x\\:"), None);
        assert_eq!(head(b"x /**/ y:"), None);
    }

    #[test]
    fn respect_token_and_slice_limits() {
        let src = b"! -\\2d :";
        let ts = tokenize(src);
        assert_eq!(declaration_head(src, &ts, 2), Some((3, true)));
        assert_eq!(declaration_head(src, &ts[..3], 2), None);
        assert_eq!(declaration_head(src, &ts, usize::MAX), None);
        assert!(!custom_prefix(src, Token { stop: 6, ..ts[2] }));
        assert!(!custom_prefix(&src[..5], ts[2]));
        assert!(!custom_prefix(&[], ts[2]));
    }
}
