mod tables;

pub use tables::{xid_continue, xid_start};

fn in_ranges(ranges: &[(u32, u32)], code: u32) -> bool {
    let mut low = 0;
    let mut high = ranges.len();
    while low < high {
        let mid = low + (high - low) / 2;
        let range = ranges[mid];
        if code < range.0 {
            high = mid;
        } else if range.1 < code {
            low = mid + 1;
        } else {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::{in_ranges, xid_continue, xid_start};

    #[test]
    fn closed_ranges_and_gaps() {
        let ranges = [(0, 0), (3, 5), (9, 10), (u32::MAX, u32::MAX)];
        for end in 0..=ranges.len() {
            let rs = &ranges[..end];
            for code in (0..=12).chain([u32::MAX - 1, u32::MAX]) {
                let expected = rs.iter().any(|&(lo, hi)| lo <= code && code <= hi);
                assert_eq!(in_ranges(rs, code), expected);
            }
        }
    }

    #[test]
    fn unicode_properties() {
        for code in [65, 0x3BB, 0x1_1DB0, 0x3_3479] {
            assert!(xid_start(code));
        }
        for code in [48, 95, 0x301, 0x200C, 0x200D, 0xE_01EF] {
            assert!(!xid_start(code) && xid_continue(code));
        }
        for code in [0, 36, 0x309B, 0xD800, 0x3_347A, 0x11_0000, u32::MAX] {
            assert!(!xid_start(code) && !xid_continue(code));
        }
        let mut starts = 0;
        let mut parts = 0;
        for code in 0..=0x10_FFFF {
            let start = xid_start(code);
            let part = xid_continue(code);
            assert!(!start || part, "U+{code:04X}");
            starts += u32::from(start);
            parts += u32::from(part);
        }
        assert_eq!((starts, parts), (145_893, 149_221));
    }
}
