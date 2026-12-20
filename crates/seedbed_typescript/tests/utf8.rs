#[cfg(test)]
mod tests {
    use seedbed_typescript::scan_utf8_sequence;

    #[test]
    fn every_scalar_decodes_at_a_nonzero_offset_between_invalid_bytes() {
        for ch in '\0'..=char::MAX {
            let mut bytes = [0xff; 6];
            let width = ch.encode_utf8(&mut bytes[1..]).len();
            let expected = Some((u32::from(ch), width));
            assert_eq!(scan_utf8_sequence(&bytes, 1), expected, "{ch:?}");
            assert_eq!(scan_utf8_sequence(&bytes[1..=width], 0), expected, "{ch:?}");
        }
    }

    #[test]
    fn malformed_or_incomplete_sequences_have_no_scalar() {
        for bytes in [
            b"\x80".as_slice(),
            b"\xc0\x80",
            b"\xe0\x9f\xbf",
            b"\xf0\x8f\xbf\xbf",
            b"\xed\xa0\x80",
            b"\xed\xbf\xbf",
            b"\xf4\x90\x80\x80",
            b"\xf5\x80\x80\x80",
            b"\xc2\x7f",
            b"\xe2\x82\xc0",
            b"\xf0\x90\x80\0",
            b"\xc2",
            b"\xe2\x82",
            b"\xf0\x90\x80",
        ] {
            assert_eq!(scan_utf8_sequence(bytes, 0), None, "{bytes:x?}");
        }
        assert_eq!(scan_utf8_sequence("¢".as_bytes(), 1), None);
    }

    #[test]
    fn at_or_beyond_eof_returns_none() {
        assert_eq!(scan_utf8_sequence(b"", 0), None);
        for pos in [1, 2, usize::MAX] {
            assert_eq!(scan_utf8_sequence(b"x", pos), None);
        }
    }
}
