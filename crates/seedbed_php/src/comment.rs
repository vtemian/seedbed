use crate::tags::byte_is;

pub struct Comment {
    pub stop: usize,
    pub documentation: bool,
    pub unfinished: bool,
}

fn marker(source: &[u8], pos: usize, block: bool) -> bool {
    if block {
        byte_is(source, pos, 0, b'*') & byte_is(source, pos, 1, b'/')
    } else {
        byte_is(source, pos, 0, b'\r')
            | byte_is(source, pos, 0, b'\n')
            | (byte_is(source, pos, 0, b'?') & byte_is(source, pos, 1, b'>'))
    }
}

fn boundary(source: &[u8], mut pos: usize, block: bool) -> usize {
    while pos < source.len() {
        if marker(source, pos, block) {
            break;
        }
        pos += 1;
    }
    pos
}

fn block(source: &[u8], pos: usize) -> Comment {
    let documentation = byte_is(source, pos, 0, b'*')
        & (byte_is(source, pos, 1, b' ')
            | byte_is(source, pos, 1, b'\t')
            | byte_is(source, pos, 1, b'\n')
            | byte_is(source, pos, 1, b'\r'));
    let end = boundary(source, pos, true);
    let unfinished = end >= source.len();
    Comment {
        stop: if unfinished { end } else { end + 2 },
        documentation,
        unfinished,
    }
}

#[must_use]
pub fn read_comment(source: &[u8], pos: usize, property: bool) -> Option<Comment> {
    let start = if byte_is(source, pos, 0, b'#') {
        if !property && byte_is(source, pos, 1, b'[') {
            return None;
        }
        pos + 1
    } else {
        if !byte_is(source, pos, 0, b'/') {
            return None;
        }
        if byte_is(source, pos, 1, b'*') {
            return Some(block(source, pos + 2));
        }
        if !byte_is(source, pos, 1, b'/') {
            return None;
        }
        pos + 2
    };
    Some(Comment {
        stop: boundary(source, start, false),
        documentation: false,
        unfinished: false,
    })
}

#[cfg(test)]
mod tests {
    use super::read_comment;

    fn at(source: &[u8], pos: usize, property: bool) -> Option<(usize, bool, bool)> {
        read_comment(source, pos, property).map(|c| (c.stop, c.documentation, c.unfinished))
    }

    #[test]
    fn first_marker_ends_the_comment() {
        assert_eq!(at(b"//a\0??>\r\n", 0, false), Some((5, false, false)));
        assert_eq!(at(b"x#\xff\r\n", 1, false), Some((3, false, false)));
        assert_eq!(at(b"/*/", 0, false), Some((3, false, true)));
        assert_eq!(at(b"/**/", 0, false), Some((4, false, false)));
        assert_eq!(at(b"x/** ?>\0**/*/", 1, true), Some((11, true, false)));
        assert_eq!(at(b"/**\n", 0, false), Some((4, true, true)));
    }

    #[test]
    fn property_context_and_short_inputs() {
        assert_eq!(at(b"#[A]\nx", 0, true), Some((4, false, false)));
        assert_eq!(at(b"#[A]\nx", 0, false), None);
        assert_eq!(at(b"#", 0, false), Some((1, false, false)));
        assert_eq!(at(b"//", 0, true), Some((2, false, false)));
        assert_eq!(at(b"/", 0, true), None);
        assert_eq!(at(b"/*", 2, false), None);
        assert_eq!(at(b"/*", usize::MAX, false), None);
        assert_eq!(at(b"", 0, true), None);
    }
}
