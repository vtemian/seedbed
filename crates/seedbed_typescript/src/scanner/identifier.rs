use super::unicode::{id_continue, id_start};

fn in_ranges(ranges: &[(u32, u32)], code: u32) -> bool {
    let mut low = 0;
    let mut high = ranges.len();
    while low < high {
        let middle = low + (high - low) / 2;
        let range = ranges[middle];
        if code < range.0 {
            high = middle;
        } else if code > range.1 {
            low = middle + 1;
        } else {
            return true;
        }
    }
    false
}

fn ascii_start(code: u32) -> bool {
    matches!(code, 36 | 95 | 65..=90 | 97..=122)
}

#[must_use]
pub fn is_identifier_start(code: u32) -> bool {
    if code < 128 {
        return ascii_start(code);
    }
    in_ranges(id_start(code), code)
}

#[must_use]
pub fn is_identifier_part(code: u32) -> bool {
    if code < 128 {
        return ascii_start(code) || matches!(code, 48..=57);
    }
    in_ranges(id_continue(code), code)
}

#[cfg(test)]
mod tests {
    use super::{in_ranges, is_identifier_part, is_identifier_start};

    #[test]
    fn binary_search_preserves_both_endpoints_and_gaps() {
        let ranges = [(0, 0), (3, 5), (9, 10), (u32::MAX, u32::MAX)];
        for code in [0, 3, 4, 5, 9, 10, u32::MAX] {
            assert!(in_ranges(&ranges, code));
        }
        for code in [1, 2, 6, 8, 11, u32::MAX - 1] {
            assert!(!in_ranges(&ranges, code));
        }
        assert!(!in_ranges(&[], 0));
    }

    #[test]
    fn identifier_classes_include_the_language_additions_and_unicode_id() {
        for code in [36, 65, 95, 122, 0x309B, 0x1_0400, 0x2_EBF0, 0x3_23AF] {
            assert!(is_identifier_start(code));
            assert!(is_identifier_part(code));
        }
        for code in [
            48, 57, 0xB7, 0x301, 0x200C, 0x200D, 0x30FB, 0xFF65, 0xE_01EF,
        ] {
            assert!(!is_identifier_start(code));
            assert!(is_identifier_part(code));
        }
        for code in [
            0,
            35,
            45,
            58,
            127,
            128,
            0x1C89,
            0xD800,
            0x3_23B0,
            0x11_0000,
            u32::MAX,
        ] {
            assert!(!is_identifier_start(code));
            assert!(!is_identifier_part(code));
        }
    }

    #[test]
    fn every_start_is_a_continuation() {
        let mut starts = 0;
        let mut parts = 0;
        for code in 0..=0x10_FFFF {
            let start = is_identifier_start(code);
            let part = is_identifier_part(code);
            assert!(!start || part, "U+{code:04X}");
            starts += u32::from(start);
            parts += u32::from(part);
        }
        assert_eq!((starts, parts), (136_969, 140_109));
    }
}
