#[cfg(test)]
mod tests {
    use seedbed_typescript::LexError::{InvalidPosition, InvalidUtf8};
    use seedbed_typescript::{scan_source_character, scan_utf8_sequence, validate_utf8};

    #[test]
    fn every_scalar_decodes_at_a_nonzero_offset_between_invalid_bytes() {
        for ch in '\0'..=char::MAX {
            let mut bytes = [0xff; 6];
            let width = ch.encode_utf8(&mut bytes[1..]).len();
            let expected = Some((u32::from(ch), width));
            assert_eq!(scan_utf8_sequence(&bytes, 1), expected, "{ch:?}");
            assert_eq!(scan_utf8_sequence(&bytes[1..=width], 0), expected, "{ch:?}");
            assert!(matches!(scan_source_character(&bytes, 1),
                Ok(Some(step)) if step.value == u32::from(ch) && step.next == 1 + width));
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
            assert!(matches!(
                scan_source_character(bytes, 0),
                Err(InvalidUtf8 { offset: 0 })
            ));
            assert!(matches!(
                validate_utf8(bytes, 0),
                Err(InvalidUtf8 { offset: 0 })
            ));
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

    #[test]
    fn a_valid_suffix_preserves_the_bom_and_nul() {
        let src = b"\xff\xef\xbb\xbf\0\xf0\x9f\x98\x80";
        assert!(matches!(
            validate_utf8(src, 0),
            Err(InvalidUtf8 { offset: 0 })
        ));
        assert!(validate_utf8(src, 1).is_ok());
        assert!(matches!(scan_source_character(src, 1),
            Ok(Some(step)) if step.value == 0xfeff && step.next == 4));
        assert!(matches!(scan_source_character(src, 4),
            Ok(Some(step)) if step.value == 0 && step.next == 5));
        assert!(matches!(
            validate_utf8(src, 2),
            Err(InvalidUtf8 { offset: 2 })
        ));
    }

    #[test]
    fn validation_reports_the_first_malformed_sequence_even_in_comments() {
        for src in [b"x;\n// \xe2\x82\n\xff".as_slice(), b"\xc2\xa2/*x \x80*/"] {
            assert!(matches!(
                validate_utf8(src, 2),
                Err(InvalidUtf8 { offset: 6 })
            ));
            assert!(matches!(
                scan_source_character(src, 6),
                Err(InvalidUtf8 { offset: 6 })
            ));
        }
    }

    #[test]
    fn only_exact_eof_is_an_empty_suffix() {
        let src = b"\xff";
        assert!(matches!(scan_source_character(src, 1), Ok(None)));
        assert!(validate_utf8(src, 1).is_ok());
        for pos in [2, usize::MAX] {
            assert!(
                matches!(scan_source_character(src, pos), Err(InvalidPosition { offset }) if offset == pos)
            );
            assert!(
                matches!(validate_utf8(src, pos), Err(InvalidPosition { offset }) if offset == pos)
            );
        }
    }
}
