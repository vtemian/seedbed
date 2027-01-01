use crate::{
    BlockError, CommentStyle, LexError, LexIssue, TokenKind, block_comment, line_comment,
    whitespace_end,
};

pub fn scan_trivia(src: &[u8], pos: usize) -> Result<Option<(TokenKind, usize)>, LexError> {
    let stop = whitespace_end(src, pos);
    if stop != pos {
        return Ok(Some((TokenKind::Whitespace, stop)));
    }
    let start = match line_comment(src, pos) {
        Err(i) => i,
        Ok(Some((style, next))) => return Ok(Some((TokenKind::Line(style), next))),
        Ok(None) => match block_comment(src, pos) {
            Err(BlockError::BareCr(i)) => i,
            Err(BlockError::Unterminated(style, i)) => {
                return Err(LexError {
                    issue: LexIssue::Unterminated(style),
                    start: i,
                    stop: src.len(),
                });
            }
            Ok(Some((style, next))) => return Ok(Some((TokenKind::Block(style), next))),
            Ok(None) => return Ok(None),
        },
    };
    Err(LexError {
        issue: LexIssue::BareCr,
        start,
        stop: start + 1,
    })
}

fn trivia_step(src: &[u8], pos: usize) -> usize {
    let stop = whitespace_end(src, pos);
    if stop != pos {
        return stop;
    }
    if let Ok(Some((CommentStyle::Ordinary, next))) = line_comment(src, pos) {
        return next;
    }
    if let Ok(Some((CommentStyle::Ordinary, next))) = block_comment(src, pos) {
        return next;
    }
    pos
}

#[must_use]
pub fn trivia_end(src: &[u8], mut pos: usize) -> usize {
    loop {
        let next = trivia_step(src, pos);
        if next == pos {
            return pos;
        }
        pos = next;
    }
}

#[cfg(test)]
mod tests {
    use super::CommentStyle::{Inner, Ordinary, Outer};
    use super::LexIssue::{BareCr, Unterminated};
    use super::TokenKind::{Block, Line, Whitespace};
    use super::{LexError, scan_trivia, trivia_end, trivia_step};

    #[test]
    fn individual_trivia_ranges() {
        let src = "x///λ\r\n\u{85}/*/*a*/*//*!*/ //z".as_bytes();
        assert!(matches!(scan_trivia(src, 0), Ok(None)));
        assert!(matches!(scan_trivia(src, 1), Ok(Some((Line(Outer), 6)))));
        assert!(matches!(scan_trivia(src, 6), Ok(Some((Whitespace, 10)))));
        assert!(matches!(
            scan_trivia(src, 10),
            Ok(Some((Block(Ordinary), 19)))
        ));
        assert!(matches!(scan_trivia(src, 19), Ok(Some((Block(Inner), 24)))));
        assert!(matches!(scan_trivia(src, 24), Ok(Some((Whitespace, 25)))));
        assert!(matches!(
            scan_trivia(src, 25),
            Ok(Some((Line(Ordinary), 28)))
        ));
        assert!(matches!(scan_trivia(src, 28), Ok(None)));
        assert!(matches!(scan_trivia(src, usize::MAX), Ok(None)));
        assert!(matches!(scan_trivia(b"/", 0), Ok(None)));
    }

    #[test]
    fn committed_trivia_errors() {
        for src in ["x///λ\r\r\n", "x//!λ\r", "x/*!λ\r*/", "x/**λ\r*/"] {
            let result = scan_trivia(src.as_bytes(), 1);
            assert!(matches!(
                result,
                Err(LexError {
                    issue: BareCr,
                    start: 6,
                    stop: 7
                })
            ));
        }
        let result = scan_trivia(b"x/**\r/*z*/", 1);
        assert!(matches!(
            result,
            Err(LexError {
                issue: Unterminated(Outer),
                start: 1,
                stop: 10
            })
        ));
        let result = scan_trivia(b"/*", 0);
        assert!(matches!(
            result,
            Err(LexError {
                issue: Unterminated(Ordinary),
                start: 0,
                stop: 2
            })
        ));
    }

    #[test]
    fn ordinary_comments_across_lines() {
        let src = "x\u{200F}/*a/*b*/c*/////λ\r\n\t[allow(x)]".as_bytes();
        let mut pos = 1;
        for expected in [4, 15, 21, 24] {
            pos = trivia_step(src, pos);
            assert_eq!(pos, expected);
        }
        assert_eq!(trivia_end(src, 0), 0);
        assert_eq!(trivia_end(src, 1), pos);
        assert_eq!(&src[pos..], b"[allow(x)]");
        for text in [
            "",
            " ",
            "//",
            "////",
            "/**/",
            "/***/",
            "/* /*!a*/ */",
            " //\r",
        ] {
            assert_eq!(trivia_end(text.as_bytes(), 0), text.len());
        }
    }

    #[test]
    fn stop_before_documentation_or_error() {
        for text in [
            " ///x", " //!x", " /*!*/", " /**x*/", " /**\r*/", " /*", " /",
        ] {
            assert_eq!(trivia_end(text.as_bytes(), 0), 1);
        }
        assert_eq!(trivia_end(b"//a\n /* /* */", 0), 5);
        assert_eq!(trivia_end(b"/**/ \xff", 0), 5);
        assert_eq!(trivia_end(b"", usize::MAX), usize::MAX);
    }
}
