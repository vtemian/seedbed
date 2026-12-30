use crate::{CommentStyle, block_comment, line_comment, whitespace_end};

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
    use super::{trivia_end, trivia_step};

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
