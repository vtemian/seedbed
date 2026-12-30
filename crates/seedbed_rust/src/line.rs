use crate::normalized_byte;

pub fn line_end(src: &[u8], mut pos: usize, doc: bool) -> Result<usize, usize> {
    while let Some(step) = normalized_byte(src, pos) {
        if step.value == b'\n' {
            break;
        }
        if doc && step.value == b'\r' {
            return Err(pos);
        }
        pos = step.next;
    }
    Ok(pos)
}

pub enum CommentStyle {
    Ordinary,
    Inner,
    Outer,
}

pub(crate) fn after_byte(src: &[u8], pos: usize, byte: u8) -> Option<usize> {
    if pos < src.len() && src[pos] == byte {
        Some(pos + 1)
    } else {
        None
    }
}

fn line_style(src: &[u8], body: usize) -> CommentStyle {
    if after_byte(src, body, b'!').is_some() {
        return CommentStyle::Inner;
    }
    if let Some(next) = after_byte(src, body, b'/')
        && after_byte(src, next, b'/').is_none()
    {
        return CommentStyle::Outer;
    }
    CommentStyle::Ordinary
}

pub fn line_comment(src: &[u8], pos: usize) -> Result<Option<(CommentStyle, usize)>, usize> {
    let Some(next) = after_byte(src, pos, b'/') else {
        return Ok(None);
    };
    let Some(body) = after_byte(src, next, b'/') else {
        return Ok(None);
    };
    let style = line_style(src, body);
    match line_end(src, body, !matches!(style, CommentStyle::Ordinary)) {
        Ok(stop) => Ok(Some((style, stop))),
        Err(at) => Err(at),
    }
}

#[must_use]
pub fn first_bare_cr(src: &[u8], mut pos: usize, stop: usize) -> Option<usize> {
    while pos < stop && pos < src.len() {
        if let Some(next) = after_byte(src, pos, b'\r')
            && after_byte(src, next, b'\n').is_none()
        {
            return Some(pos);
        }
        pos += 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::CommentStyle::{Inner, Ordinary, Outer};
    use super::{after_byte, first_bare_cr, line_comment, line_end};

    #[test]
    fn bounded_bare_cr_uses_file_normalization() {
        let src = "λ\r\n\r\r\n\0😀\r".as_bytes();
        assert_eq!(first_bare_cr(src, 0, 3), None);
        assert_eq!(first_bare_cr(src, 0, 4), None);
        assert_eq!(first_bare_cr(src, 0, 5), Some(4));
        assert_eq!(first_bare_cr(src, 5, 12), None);
        assert_eq!(first_bare_cr(src, 5, usize::MAX), Some(12));
        assert_eq!(first_bare_cr(src, 5, 4), None);
        assert_eq!(first_bare_cr(src, 12, 13), Some(12));
        assert_eq!(first_bare_cr(src, 13, usize::MAX), None);
        assert_eq!(first_bare_cr(b"", 0, usize::MAX), None);
        for pair in u16::MIN..=u16::MAX {
            let src @ [a, b] = pair.to_be_bytes();
            let expected = match [a, b] {
                [b'\r', b'\n'] => None,
                [b'\r', _] => Some(0),
                [_, b'\r'] => Some(1),
                _ => None,
            };
            assert_eq!(first_bare_cr(&src, 0, 2), expected);
            assert_eq!(first_bare_cr(&src, 0, 1), expected.filter(|&i| i == 0));
        }
    }

    #[test]
    fn line_openers_and_empty_bodies() {
        for pair in u16::MIN..=u16::MAX {
            let src = pair.to_be_bytes();
            assert_eq!(after_byte(&src, 0, src[0]), Some(1));
            let result = line_comment(&src, 0);
            if src == *b"//" {
                assert!(matches!(result, Ok(Some((Ordinary, 2)))));
            } else {
                assert!(matches!(result, Ok(None)));
            }
        }
        assert!(matches!(line_comment(b"//", usize::MAX), Ok(None)));
        assert!(matches!(line_comment(b"//\n", 0), Ok(Some((Ordinary, 2)))));
        assert!(matches!(line_comment(b"///", 0), Ok(Some((Outer, 3)))));
        assert!(matches!(line_comment(b"//!", 0), Ok(Some((Inner, 3)))));
        assert!(matches!(line_comment(b"////", 0), Ok(Some((Ordinary, 4)))));
    }

    #[test]
    fn doc_cr_and_original_byte_ranges() {
        let src = "x///λ\r\n//!😀\n".as_bytes();
        assert!(matches!(line_comment(src, 1), Ok(Some((Outer, 6)))));
        assert!(matches!(line_comment(src, 8), Ok(Some((Inner, 15)))));
        assert!(matches!(line_comment("///λ\r\r\n".as_bytes(), 0), Err(5)));
        assert!(matches!(line_comment(b"//!\rX\r", 0), Err(3)));
        assert!(matches!(line_comment(b"///a\r", 0), Err(4)));
        assert!(matches!(
            line_comment(b"////\r", 0),
            Ok(Some((Ordinary, 5)))
        ));
        let text = "//\r\u{85}\u{2028}\u{2029}\0\r\n".as_bytes();
        assert!(matches!(line_comment(text, 0), Ok(Some((Ordinary, 12)))));
    }

    #[test]
    fn only_lf_and_crlf_end_lines() {
        let src = "x\r\u{85}\u{2028}\u{2029}\0\r\n".as_bytes();
        assert_eq!(line_end(src, 0, false), Ok(11));
        assert_eq!(line_end(src, 1, true), Err(1));
        assert_eq!(line_end(src, 2, true), Ok(11));
        assert_eq!(line_end(src, 11, true), Ok(11));
        assert_eq!(line_end(src, 12, true), Ok(12));
        assert_eq!(line_end(src, 13, true), Ok(13));
        assert_eq!(line_end(src, usize::MAX, false), Ok(usize::MAX));
        assert_eq!(line_end(&[b'x'; 8192], 0, true), Ok(8192));
    }

    #[test]
    fn first_bare_cr_in_doc_content() {
        assert_eq!(line_end(b"a\r\r\n", 0, true), Err(1));
        assert_eq!(line_end(b"a\r\r\n", 0, false), Ok(2));
        assert_eq!(line_end(b"a\r\nx\r", 0, true), Ok(1));
        assert_eq!(line_end(b"a\r\nx\r", 3, true), Err(4));
        for pair in u16::MIN..=u16::MAX {
            let src @ [a, b] = pair.to_be_bytes();
            let end = match [a, b] {
                [b'\n', _] | [b'\r', b'\n'] => 0,
                [_, b'\n'] => 1,
                _ => 2,
            };
            assert_eq!(line_end(&src, 0, false), Ok(end));
            let cr = src[..end].iter().position(|&x| x == b'\r');
            assert_eq!(line_end(&src, 0, true), cr.map_or(Ok(end), Err));
        }
    }
}
