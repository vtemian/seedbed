use crate::line::{CommentStyle, after_byte, first_bare_cr};

pub(crate) fn after_pair(src: &[u8], pos: usize, first: u8, second: u8) -> Option<usize> {
    if let Some(next) = after_byte(src, pos, first) {
        after_byte(src, next, second)
    } else {
        None
    }
}

#[must_use]
pub fn block_end(src: &[u8], mut pos: usize) -> Option<usize> {
    let mut depth = 0_usize;
    while pos < src.len() {
        if let Some(next) = after_pair(src, pos, b'/', b'*') {
            depth += 1;
            pos = next;
        } else if let Some(next) = after_pair(src, pos, b'*', b'/') {
            if depth == 0 {
                return Some(next);
            }
            depth -= 1;
            pos = next;
        } else {
            pos += 1;
        }
    }
    None
}

pub enum BlockError {
    Unterminated(CommentStyle, usize),
    BareCr(usize),
}

fn block_style(src: &[u8], body: usize) -> CommentStyle {
    if after_byte(src, body, b'!').is_some() {
        return CommentStyle::Inner;
    }
    if let Some(next) = after_byte(src, body, b'*')
        && after_byte(src, next, b'*').is_none()
        && after_byte(src, next, b'/').is_none()
    {
        return CommentStyle::Outer;
    }
    CommentStyle::Ordinary
}

pub fn block_comment(src: &[u8], pos: usize) -> Result<Option<(CommentStyle, usize)>, BlockError> {
    let Some(body) = after_pair(src, pos, b'/', b'*') else {
        return Ok(None);
    };
    let style = block_style(src, body);
    let Some(stop) = block_end(src, body) else {
        return Err(BlockError::Unterminated(style, pos));
    };
    if !matches!(style, CommentStyle::Ordinary)
        && let Some(i) = first_bare_cr(src, body, stop)
    {
        return Err(BlockError::BareCr(i));
    }
    Ok(Some((style, stop)))
}

#[cfg(test)]
mod tests {
    use super::BlockError::{BareCr, Unterminated};
    use super::CommentStyle::{Inner, Ordinary, Outer};
    use super::{after_pair, block_comment, block_end};

    #[test]
    fn block_openers_and_doc_styles() {
        assert!(matches!(block_comment(b"/", 0), Ok(None)));
        assert!(matches!(block_comment(b"//", 0), Ok(None)));
        assert!(matches!(block_comment(b"/*", usize::MAX), Ok(None)));
        for src in ["/**/", "/***/", "/****/", "/* /**a*/ */", "/* /*!a*/ */"] {
            let result = block_comment(src.as_bytes(), 0);
            assert!(matches!(result, Ok(Some((Ordinary, n))) if n == src.len()));
        }
        for src in ["/**!*/", "/** /****/ */", "/** /*a*/ /**b*/ /*!c*/ */"] {
            let result = block_comment(src.as_bytes(), 0);
            assert!(matches!(result, Ok(Some((Outer, n))) if n == src.len()));
        }
        for src in ["/*!*/", "/*!/**/a*/", "/*!λ\r\n/*\r\n*/ */"] {
            let result = block_comment(src.as_bytes(), 0);
            assert!(matches!(result, Ok(Some((Inner, n))) if n == src.len()));
        }
    }

    #[test]
    fn resume_after_each_nested_style() {
        let src = b"/* /*!*/ /**x*/ /**/ */";
        assert!(matches!(block_comment(src, 3), Ok(Some((Inner, 8)))));
        assert!(matches!(block_comment(src, 9), Ok(Some((Outer, 15)))));
        assert!(matches!(block_comment(src, 16), Ok(Some((Ordinary, 20)))));
        for start in [2, 8, 15, 20] {
            assert_eq!(block_end(src, start), Some(src.len()));
            assert_eq!(block_end(&src[..21], start), None);
        }
    }

    #[test]
    fn first_block_error() {
        for src in ["/*", "/***", "/*/", "/*/*/", "/* /* */"] {
            let result = block_comment(src.as_bytes(), 0);
            assert!(matches!(result, Err(Unterminated(Ordinary, 0))));
        }
        let unfinished = block_comment(b"x/**\r", 1);
        assert!(matches!(unfinished, Err(Unterminated(Outer, 1))));
        let inner = block_comment(b"/*!\r", 0);
        assert!(matches!(inner, Err(Unterminated(Inner, 0))));
        let nested = block_comment(b"/**a /*\r*/ */", 0);
        assert!(matches!(nested, Err(BareCr(7))));
        let ordinary = block_comment(b"/* /**\r*/ */", 0);
        assert!(matches!(ordinary, Ok(Some((Ordinary, 12)))));
        let multiple = block_comment(b"/**a\r/* \r */ */", 0);
        assert!(matches!(multiple, Err(BareCr(4))));
        let outside = block_comment(b"/*!*/\r", 0);
        assert!(matches!(outside, Ok(Some((Inner, 5)))));
    }

    fn remainder(src: &[u8]) -> Option<&[u8]> {
        match src {
            [b'*', b'/', rest @ ..] => Some(rest),
            [b'/', b'*', rest @ ..] => remainder(remainder(rest)?),
            [_, rest @ ..] => remainder(rest),
            [] => None,
        }
    }

    fn check_word(src: &mut [u8], mut word: usize) {
        for byte in &mut *src {
            *byte = b"/*x"[word % 3];
            word /= 3;
        }
        let end = remainder(src).map(|rest| src.len() - rest.len());
        assert_eq!(block_end(src, 0), end, "{src:?}");
    }

    #[test]
    fn first_balanced_close() {
        let mut src = [0; 9];
        let mut count = 1;
        for len in 0..=src.len() {
            for word in 0..count {
                check_word(&mut src[..len], word);
            }
            count *= 3;
        }
    }

    #[test]
    fn nested_and_overlapping_pairs() {
        assert_eq!(after_pair(b"/*", 0, b'/', b'*'), Some(2));
        assert_eq!(after_pair(b"/", 0, b'/', b'*'), None);
        assert_eq!(after_pair(b"/*", usize::MAX, b'/', b'*'), None);
        assert_eq!(block_end(b"/**/*/", 2), Some(4));
        assert_eq!(block_end(b"/*/**/*/", 2), Some(8));
        assert_eq!(block_end(b"/*/", 2), None);
        assert_eq!(block_end(b"/*/*/", 2), None);
        assert_eq!(block_end(b"/* /* */", 2), None);
        assert_eq!(block_end(b"*/", usize::MAX), None);
        let mut src = [0; 8192];
        for pair in src[..4096].chunks_exact_mut(2) {
            pair.copy_from_slice(b"/*");
        }
        for pair in src[4096..].chunks_exact_mut(2) {
            pair.copy_from_slice(b"*/");
        }
        assert_eq!(block_end(&src, 2), Some(8192));
        assert_eq!(block_end(&src[..8191], 2), None);
    }
}
