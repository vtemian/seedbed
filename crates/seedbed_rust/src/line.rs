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

#[cfg(test)]
mod tests {
    use super::line_end;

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
