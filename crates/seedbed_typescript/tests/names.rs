#[cfg(test)]
mod tests {
    use seedbed_typescript::EscapeForm::{Braced, Fixed};
    use seedbed_typescript::LexError::{
        InvalidPosition, InvalidUtf8, UnexpectedByte, UnexpectedEndOfText,
        UnterminatedUnicodeEscape,
    };
    use seedbed_typescript::{
        IdentifierName, LexError, replay_unit, scan_identifier_name as ordinary,
        scan_jsx_identifier as jsx, scan_private_identifier as private,
    };

    type Reader = fn(&[u8], usize) -> Result<Option<IdentifierName>, LexError>;

    fn check(read: Reader, text: &str, span: (usize, usize), decoded: &str, flags: (bool, bool)) {
        let src = text.as_bytes();
        let (mut pos, stop) = span;
        let name = read(src, pos).ok().unwrap().unwrap();
        assert_eq!((name.span.start, name.span.stop), span);
        assert_eq!((name.info.fixed, name.info.braced), flags);
        for ch in decoded.chars() {
            let unit = replay_unit(src, pos, stop).unwrap();
            assert_eq!(unit.value, u32::from(ch));
            let raw = &text[pos..unit.next];
            match unit.escape {
                None => assert!(raw.chars().eq([ch])),
                Some(Fixed) => assert_eq!(raw, format!(r"\u{:04x}", unit.value)),
                Some(Braced) => assert!(raw.starts_with(r"\u{") && raw.ends_with('}')),
            }
            pos = unit.next;
        }
        assert_eq!(pos, stop);
        assert!(replay_unit(src, pos, stop).is_none());
    }

    #[test]
    fn mixed_escapes_preserve_the_intervening_literal() {
        let ts = include_str!("../resources/differences/identifier/identifier_name__1.ts");
        let tsx = include_str!("../resources/differences/identifier/identifier_name__2.tsx");
        check(ordinary, ts, (0, 13), "abc", (true, true));
        check(ordinary, tsx, (0, 13), "izf", (true, true));
        check(ordinary, r"\u{61}𐐀\u{62}x!", (0, 17), "a𐐀bx", (false, true));
    }

    #[test]
    fn ordinary_private_and_jsx_names_end_at_different_boundaries() {
        check(ordinary, r" $_0\u0020x", (1, 4), "$_0", (false, false));
        check(private, r"x#\u0069f;", (1, 9), "#if", (true, false));
        check(private, r"#\u{10400}0;", (0, 11), "#𐐀0", (false, true));
        check(ordinary, "x-9:y", (0, 1), "x", (false, false));
        check(jsx, "x-9:y", (0, 3), "x-9", (false, false));
        check(jsx, r"x\u002Dy", (0, 1), "x", (false, false));
    }

    #[test]
    fn invalid_start_is_a_miss_unless_the_hash_was_consumed() {
        for read in [ordinary, jsx] {
            for text in ["", "-x", "1", "\u{301}", r"\u0030", "#x"] {
                assert!(matches!(read(text.as_bytes(), 0), Ok(None)));
            }
        }
        assert!(matches!(private(b"x", 0), Ok(None)));
        for text in [" #", " #1", r" #\u0030"] {
            assert!(matches!(
                private(text.as_bytes(), 1),
                Err(UnexpectedByte { offset: 1 })
            ));
        }
    }

    #[test]
    fn malformed_units_keep_their_byte_offsets() {
        assert!(matches!(
            ordinary(r"x𐐀\u{30G}".as_bytes(), 1),
            Err(UnterminatedUnicodeEscape { offset: 10 })
        ));
        assert!(matches!(
            private(br"#\u{61", 0),
            Err(UnexpectedEndOfText { offset: 6 })
        ));
        assert!(matches!(jsx(b"x-\xc2", 0), Err(InvalidUtf8 { offset: 2 })));
        assert!(matches!(
            ordinary(b"", 1),
            Err(InvalidPosition { offset: 1 })
        ));
    }

    #[test]
    fn replay_never_crosses_the_requested_stop() {
        for text in ["𐐀", r"\u0061", r"\u{10400}"] {
            let src = text.as_bytes();
            for stop in 0..src.len() {
                assert!(replay_unit(src, 0, stop).is_none());
                assert!(replay_unit(&src[..stop], 0, stop).is_none());
            }
            assert!(replay_unit(src, 0, src.len()).is_some());
        }
    }
}
