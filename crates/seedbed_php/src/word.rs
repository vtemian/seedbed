use crate::{
    Name, NameShape, after_enum, after_visibility, after_yield, keyword_candidate, label_end,
    read_name,
};

fn finish(source: &[u8], pos: usize, kind: u16) -> (u16, usize) {
    match kind {
        281 => after_yield(source, pos),
        339 => (after_enum(source, pos), pos),
        _ => after_visibility(source, pos, kind),
    }
}

fn classify(source: &[u8], pos: usize, n: &Name) -> (u16, usize) {
    match n.shape {
        NameShape::Simple => finish(source, n.stop, keyword_candidate(&source[pos..n.stop])),
        NameShape::Separator => (403, n.stop),
        NameShape::Absolute => (263, n.stop),
        NameShape::Relative => (264, n.stop),
        NameShape::Qualified => (265, n.stop),
    }
}

#[must_use]
#[expect(clippy::manual_map, reason = "The verified subset excludes closures")]
pub fn read_word(source: &[u8], pos: usize, property: bool) -> Option<(u16, usize)> {
    if property && let Some(stop) = label_end(source, pos) {
        return Some((262, stop));
    }
    match read_name(source, pos) {
        Some(n) => Some(classify(source, pos, &n)),
        None => None,
    }
}

#[cfg(test)]
mod tests {
    use super::read_word;

    #[test]
    fn qualified_before_reserved() {
        assert_eq!(read_word(b"if\\Then", 0, false), Some((265, 7)));
        assert_eq!(read_word(b"private\\set", 0, false), Some((265, 11)));
        assert_eq!(read_word(b"NameSpace\\IF", 0, false), Some((264, 12)));
        assert_eq!(read_word(b":\\yield from", 1, false), Some((263, 7)));
        assert_eq!(read_word(b"eChO\\", 0, false), Some((291, 4)));
        assert_eq!(read_word(b"\\9", 0, false), Some((403, 1)));
    }

    #[test]
    fn property_stops_at_first_label() {
        assert_eq!(read_word(b"?->if\\Then", 3, true), Some((262, 5)));
        assert_eq!(read_word(b"->private(set)", 2, true), Some((262, 9)));
        assert_eq!(read_word(b"->yield from", 2, true), Some((262, 7)));
        assert_eq!(read_word(b"->\\if", 2, true), Some((263, 5)));
        assert_eq!(read_word(b"->\\", 2, true), Some((403, 3)));
        assert_eq!(read_word(b"->0", 2, true), None);
    }

    #[test]
    fn contextual_end() {
        assert_eq!(read_word(b":priVate(SET)x", 1, false), Some((327, 13)));
        assert_eq!(
            read_word(b"yield#\nfrom $x\nfrom $y", 0, false),
            Some((282, 19))
        );
        assert_eq!(read_word(b"Yield from\xff", 0, false), Some((281, 5)));
        assert_eq!(read_word(b"enum extendsX", 0, false), Some((262, 4)));
        assert_eq!(read_word(b"enum/*a*/C", 0, false), Some((339, 4)));
    }

    #[test]
    fn bytes_and_offsets() {
        for property in [false, true] {
            assert_eq!(read_word(b":\xff_\0", 1, property), Some((262, 3)));
            assert_eq!(read_word(b"echo\x80", 0, property), Some((262, 5)));
            assert_eq!(read_word(b"\0", 0, property), None);
            assert_eq!(read_word(b"x", 1, property), None);
            assert_eq!(read_word(b"x", usize::MAX, property), None);
        }
    }
}
