pub struct ByteStep {
    pub value: u8,
    pub next: usize,
}

#[must_use]
pub fn read_byte(bytes: &[u8], pos: usize) -> Option<ByteStep> {
    if pos < bytes.len() {
        Some(ByteStep {
            value: bytes[pos],
            next: pos + 1,
        })
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::{ByteStep, read_byte};

    #[test]
    fn every_byte_including_zero_advances_one_position() {
        for byte in u8::MIN..=u8::MAX {
            let source = [0, byte];
            assert!(matches!(
                read_byte(&source, 0),
                Some(ByteStep { value: 0, next: 1 })
            ));
            assert!(
                matches!(read_byte(&source, 1), Some(ByteStep { value, next: 2 }) if value == byte)
            );
        }
    }

    #[test]
    fn reading_at_or_past_the_end_returns_none() {
        assert!(read_byte(b"", 0).is_none());
        assert!(read_byte(b"ab", 2).is_none());
        assert!(read_byte(b"ab", usize::MAX).is_none());
    }
}
