#[cfg(test)]
mod tests {
    use seedbed_typescript::Mode::{Ts, Tsx};
    use seedbed_typescript::TokenKind::{
        Dot, Ellipsis, Greater, Less, LessSlash, Question, QuestionDot, RightShift, Slash,
        SlashAssign, UnsignedRightShift, UnsignedRightShiftAssign,
    };
    use seedbed_typescript::{
        scan_division_punctuator, scan_optional_chain_punctuator, scan_punctuator,
    };

    #[test]
    fn truncation_selects_the_longest_complete_prefix() {
        let src = b"\0>>>=";
        let kinds = [
            Greater,
            RightShift,
            UnsignedRightShift,
            UnsignedRightShiftAssign,
        ];
        for (i, kind) in kinds.into_iter().enumerate() {
            let stop = i + 2;
            assert!(scan_punctuator(&src[..stop], 1, Ts) == Some((kind, stop)));
        }
        assert!(scan_punctuator(b"..", 0, Ts) == Some((Dot, 1)));
        assert!(scan_punctuator(b"....", 0, Ts) == Some((Ellipsis, 3)));
    }

    #[test]
    fn less_slash_depends_on_mode_and_leaves_block_comments_intact() {
        for src in ["x</", "x</=", "x<//"] {
            assert!(scan_punctuator(src.as_bytes(), 1, Ts) == Some((Less, 2)));
            assert!(scan_punctuator(src.as_bytes(), 1, Tsx) == Some((LessSlash, 3)));
        }
        assert!(scan_punctuator(b"x</**/>", 1, Tsx) == Some((Less, 2)));
    }

    #[test]
    fn question_dot_excludes_only_immediate_ascii_digits() {
        for digit in b'0'..=b'9' {
            let src = [0, b'?', b'.', digit];
            assert!(scan_punctuator(&src, 1, Ts) == Some((Question, 2)));
            assert_eq!(scan_optional_chain_punctuator(&src, 1), None);
        }
        for src in ["x?.", "x?.٣", "x?. 0", "x?..."] {
            assert!(scan_punctuator(src.as_bytes(), 1, Tsx) == Some((QuestionDot, 3)));
            assert_eq!(scan_optional_chain_punctuator(src.as_bytes(), 1), Some(3));
        }
    }

    #[test]
    fn division_reads_the_raw_slash_even_in_comment_openers() {
        for src in ["x/", "x//", "x/*"] {
            assert!(scan_division_punctuator(src.as_bytes(), 1) == Some((Slash, 2)));
        }
        assert!(scan_division_punctuator(b"x/=/", 1) == Some((SlashAssign, 3)));
        assert!(scan_division_punctuator(b"x</", 1).is_none());
    }

    #[test]
    fn invalid_bytes_and_out_of_bounds_offsets_miss() {
        let src = b"\xff\0#`a";
        for pos in (0..=src.len()).chain([usize::MAX]) {
            assert!(scan_punctuator(src, pos, Ts).is_none());
            assert!(scan_optional_chain_punctuator(src, pos).is_none());
            assert!(scan_division_punctuator(src, pos).is_none());
        }
    }
}
