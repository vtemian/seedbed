use crate::block::after_pair;
use crate::line::after_byte;
use crate::{line_end, normalized_byte, source_start, trivia_end};

fn shebang_end(src: &[u8], start: usize) -> usize {
    let Some(body) = after_pair(src, start, b'#', b'!') else {
        return start;
    };
    if after_byte(src, trivia_end(src, body), b'[').is_some() {
        return start;
    }
    let Ok(stop) = line_end(src, body, false) else {
        return start;
    };
    match normalized_byte(src, stop) {
        Some(lf) => lf.next,
        None => stop,
    }
}

pub fn source_prefix(src: &[u8]) -> Result<(usize, usize), usize> {
    match source_start(src) {
        Ok(start) => Ok((start, shebang_end(src, start))),
        Err(pos) => Err(pos),
    }
}

#[cfg(test)]
mod tests {
    use super::{shebang_end, source_prefix};

    fn check_line(bom: &[u8], line: &str) {
        let src = [bom, line.as_bytes()].concat();
        let expected = Ok((bom.len(), src.len()));
        assert_eq!(source_prefix(&src), expected);
        if line.ends_with('\n') {
            let file = [src.as_slice(), b"fn main() {}"].concat();
            assert_eq!(source_prefix(&file), expected);
        }
    }

    #[test]
    fn first_line_and_original_offsets() {
        for line in [
            "#!",
            "#!\r",
            "#!λ",
            "#!λ\r\n",
            "#!/bin/rustx\n",
            "#!\r\r\n",
            "#!\rX\n",
        ] {
            check_line(b"", line);
            check_line("\u{feff}".as_bytes(), line);
        }
        assert_eq!(source_prefix(b"#!\xff\n"), Err(2));
        assert_eq!(source_prefix(b"#!\n\xff"), Err(3));
        assert_eq!(source_prefix("\u{feff}\u{feff}#!".as_bytes()), Ok((3, 3)));
        assert_eq!(shebang_end(b"", usize::MAX), usize::MAX);
    }

    #[test]
    fn attribute_lookahead() {
        for text in [
            "",
            "#",
            " #!",
            "#![",
            "#!\u{2028}[",
            "#! //x\r\n[",
            "#! /* /* */ */ \n [",
            "#! /*\n*/[",
            "#! /**/ ////x\n[",
        ] {
            assert_eq!(source_prefix(text.as_bytes()), Ok((0, 0)));
        }
        let attr = "\u{feff}#! /*\n*/[allow(x)]".as_bytes();
        assert_eq!(source_prefix(attr), Ok((3, 3)));
        assert_eq!(source_prefix(b"#! /*\n*/ fn main() {}"), Ok((0, 6)));
        assert_eq!(source_prefix(b"#! ///x\n["), Ok((0, 8)));
        assert_eq!(source_prefix(b"#!\n#![allow(x)]"), Ok((0, 3)));
        for text in ["#! /*", "#! /*!a\r*/ [", "#! /**x*/ [", "#!\u{a0}["] {
            assert_eq!(source_prefix(text.as_bytes()), Ok((0, text.len())));
        }
    }
}
