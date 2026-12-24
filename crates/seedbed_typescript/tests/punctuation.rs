#[cfg(test)]
mod tests {
    use seedbed_typescript::Goal::{JsxTag, Normal, Regex, TypeDelimiter};
    use seedbed_typescript::Mode::{Ts, Tsx};
    use seedbed_typescript::TokenKind::{
        Arrow, Dot, Ellipsis, Equal, Greater, GreaterEqual, LeftShift, Less, LessSlash, Nullish,
        NullishAssign, Question, QuestionDot, RightShift, RightShiftAssign, Slash, SlashAssign,
        Star, StarAssign, UnsignedRightShift, UnsignedRightShiftAssign,
    };
    use seedbed_typescript::{
        scan_contextual_punctuator, scan_division_punctuator, scan_optional_chain_punctuator,
        scan_punctuator, scan_type_close, scan_type_open, scan_type_prefix,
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
            assert!(scan_contextual_punctuator(src, pos, TypeDelimiter, Tsx).is_none());
            assert!(scan_type_open(src, pos, Ts).is_none());
            assert!(scan_type_close(src, pos).is_none());
            assert!(scan_type_prefix(src, pos).is_none());
        }
    }

    fn nested_closes(mode: seedbed_typescript::Mode) {
        let src = b"const x:A<B<C<T>>>=a;";
        let mut pos = 15;
        for kind in [UnsignedRightShiftAssign, RightShiftAssign, GreaterEqual] {
            assert!(scan_contextual_punctuator(src, pos, Normal, mode) == Some((kind, 19)));
            for goal in [TypeDelimiter, Regex, JsxTag] {
                let hit = scan_contextual_punctuator(src, pos, goal, mode);
                assert!(hit == Some((Greater, pos + 1)));
            }
            assert_eq!(scan_type_close(src, pos), Some(pos + 1));
            assert!(scan_punctuator(src, pos, mode) == Some((kind, 19)));
            pos += 1;
        }
        assert_eq!(scan_type_close(src, pos), None);
        assert!(scan_punctuator(src, pos, mode) == Some((Equal, 19)));
    }

    #[test]
    fn nested_closes_leave_the_assignment_after_the_final_angle() {
        nested_closes(Ts);
        nested_closes(Tsx);
    }

    #[test]
    fn only_type_delimiters_split_left_shift_star_assign_and_nullish() {
        for (src, ordinary, prefix, rest, end) in [
            ("f<<T", LeftShift, Less, Less, 3),
            (":*=>", StarAssign, Star, Arrow, 4),
            (":???=", Nullish, Question, NullishAssign, 5),
        ] {
            let bytes = src.as_bytes();
            for goal in [Normal, Regex, JsxTag] {
                assert!(scan_contextual_punctuator(bytes, 1, goal, Ts) == Some((ordinary, 3)));
            }
            let hit = scan_contextual_punctuator(bytes, 1, TypeDelimiter, Ts);
            assert!(hit == Some((prefix, 2)));
            if prefix == Less {
                assert_eq!(scan_type_open(bytes, 1, Ts), Some(2));
            } else {
                assert!(scan_type_prefix(bytes, 1) == hit);
            }
            assert!(scan_punctuator(bytes, 2, Ts) == Some((rest, end)));
        }
    }

    #[test]
    fn type_open_and_prefix_respect_the_original_token() {
        assert_eq!(scan_type_open(b"</A>", 0, Ts), Some(1));
        assert_eq!(scan_type_open(b"</A>", 0, Tsx), None);
        assert_eq!(scan_type_open(b"</*x*/T>", 0, Tsx), Some(1));
        assert!(scan_type_prefix(b"*", 0) == Some((Star, 1)));
        assert!(scan_type_prefix(b"?.5", 0) == Some((Question, 1)));
        for src in ["<=", "<<=", "**", "**=", "??=", "?."] {
            let bytes = src.as_bytes();
            assert_eq!(scan_type_open(bytes, 0, Ts), None);
            assert!(scan_type_prefix(bytes, 0).is_none());
            assert!(
                scan_contextual_punctuator(bytes, 0, TypeDelimiter, Ts)
                    == scan_punctuator(bytes, 0, Ts)
            );
        }
    }
}
