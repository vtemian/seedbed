fn byte_index(offset: u32) -> usize {
    let b = offset.to_le_bytes();
    usize::from(b[0])
        + 256 * usize::from(b[1])
        + 65_536 * usize::from(b[2])
        + 16_777_216 * usize::from(b[3])
}

#[must_use]
pub fn spells(src: &[u8], start: u32, stop: u32, key: &[u8]) -> bool {
    let lo = byte_index(start);
    let hi = byte_index(stop);
    lo <= hi && hi <= src.len() && &src[lo..hi] == key
}

#[cfg(test)]
mod tests {
    use super::{byte_index, spells};

    #[test]
    fn every_byte_of_an_offset() {
        for i in [0, 8, 16, 24] {
            for byte in 0..=255_u32 {
                let offset = byte << i;
                assert_eq!(byte_index(offset), usize::try_from(offset).unwrap());
            }
        }
        assert_eq!(byte_index(u32::MAX), usize::try_from(u32::MAX).unwrap());
    }

    #[test]
    fn exact_original_range() {
        let src = "λ\r\nfn main() {}".as_bytes();
        assert!(spells(src, 4, 6, b"fn"));
        assert!(spells(src, 7, 11, b"main"));
        assert!(spells(src, 1, 4, b"\xbb\r\n"));
        assert!(!spells(src, 7, 11, b"Main"));
        assert!(!spells(src, 7, 12, b"main"));
        assert!(!spells(src, 7, 10, b"main"));
        assert!(spells(src, 16, 16, b""));
        assert!(!spells(src, 15, 17, b"}"));
        assert!(!spells(src, 6, 4, b""));
        assert!(!spells(src, u32::MAX, u32::MAX, b""));
        assert!(spells(&[], 0, 0, b""));
    }
}
