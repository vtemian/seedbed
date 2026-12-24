#[cfg(test)]
mod tests {
    use seedbed_typescript::{
        scan_line_terminator, scan_line_terminator_sequence, scan_white_space, space_run,
    };

    #[test]
    fn every_scalar_has_the_expected_space_and_line_class() {
        let mut spaces = 0;
        let mut lines = 0;
        for ch in '\0'..=char::MAX {
            let mut bytes = [0xff; 6];
            let end = 1 + ch.encode_utf8(&mut bytes[1..]).len();
            let line = matches!(ch, '\r' | '\n' | '\u{2028}' | '\u{2029}');
            let space = !line && (ch.is_whitespace() || matches!(ch, '\u{200b}' | '\u{feff}'));
            assert_eq!(scan_white_space(&bytes, 1), space.then_some(end), "{ch:?}");
            assert_eq!(
                scan_line_terminator(&bytes, 1),
                line.then_some(end),
                "{ch:?}"
            );
            spaces += usize::from(space);
            lines += usize::from(line);
        }
        assert_eq!((spaces, lines), (23, 4));
    }

    #[test]
    fn mixed_run_stops_before_a_line_or_a_non_space() {
        let src = "x\t\u{85}\u{200b}\u{feff} \u{2028}\u{a0}\u{200c}".as_bytes();
        assert_eq!(scan_white_space(src, 1), Some(2));
        assert_eq!(space_run(src, 1), 11);
        assert_eq!(space_run(src, 11), 11);
        assert_eq!(scan_line_terminator(src, 11), Some(14));
        assert_eq!(space_run(src, 14), 16);
        assert_eq!(space_run(&src[..11], 1), 11);
    }

    #[test]
    fn only_a_sequence_consumes_both_bytes_of_crlf() {
        assert_eq!(scan_line_terminator(b"x\r\n", 1), Some(2));
        assert_eq!(scan_line_terminator_sequence(b"x\r\n", 1), Some(3));
    }

    #[test]
    fn malformed_or_absent_input_stops_at_the_cursor() {
        for src in [b" \xe2\x80".as_slice(), b" \xc0\xa0", b" \x80", b" "] {
            assert_eq!(space_run(src, 0), 1);
            for pos in [1, src.len(), src.len() + 1, usize::MAX] {
                assert_eq!(scan_white_space(src, pos), None);
                assert_eq!(scan_line_terminator(src, pos), None);
                assert_eq!(space_run(src, pos), pos);
            }
        }
    }
}
