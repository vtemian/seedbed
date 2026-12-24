use alloc::vec::Vec;

use super::conflict::scan_conflict_marker;
use super::run::{Run, match_pair, scan_run};
use super::scan_line_terminator_sequence;
use super::space::space_run;
use crate::error::LexError;
use crate::source::read_byte;
use crate::text::Span;
use crate::token::{Trivia, TriviaKind};

fn piece(kind: TriviaKind, start: usize, stop: usize) -> Trivia {
    Trivia {
        kind,
        span: Span { start, stop },
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn bom_end(bytes: &[u8], pos: usize) -> Option<usize> {
    let Some(pair) = match_pair(bytes, pos, 0xef, 0xbb) else {
        return None;
    };
    let Some(last) = read_byte(bytes, pair) else {
        return None;
    };
    if last.value == 0xbf {
        Some(last.next)
    } else {
        None
    }
}

pub fn scan_source_start(bytes: &[u8], pos: usize) -> Result<Option<Trivia>, LexError> {
    if let Some(body) = match_pair(bytes, pos, b'#', b'!') {
        if pos != 0 {
            return Err(LexError::MisplacedHashbang { offset: pos });
        }
        let stop = scan_run(bytes, body, Run::LineText);
        return Ok(Some(piece(TriviaKind::Hashbang, pos, stop)));
    }
    if pos != 0 {
        return Ok(None);
    }
    match bom_end(bytes, pos) {
        Some(mark) => Ok(Some(piece(TriviaKind::Space, pos, space_run(bytes, mark)))),
        None => Ok(None),
    }
}

fn block_comment(bytes: &[u8], pos: usize, body: usize) -> Result<Option<Trivia>, LexError> {
    let first = scan_run(bytes, body, Run::BeforeBreak);
    let close = scan_run(bytes, first, Run::BeforeClose);
    let Some(stop) = match_pair(bytes, close, b'*', b'/') else {
        return Err(LexError::UnterminatedComment { offset: close });
    };
    let kind = TriviaKind::BlockComment {
        has_line_break: first < close,
    };
    Ok(Some(piece(kind, pos, stop)))
}

fn scan_single_line_comment(bytes: &[u8], pos: usize) -> Option<Trivia> {
    match match_pair(bytes, pos, b'/', b'/') {
        Some(body) => {
            let stop = scan_run(bytes, body, Run::LineText);
            Some(piece(TriviaKind::LineComment, pos, stop))
        }
        None => None,
    }
}

fn scan_multi_line_comment(bytes: &[u8], pos: usize) -> Result<Option<Trivia>, LexError> {
    match match_pair(bytes, pos, b'/', b'*') {
        Some(body) => block_comment(bytes, pos, body),
        None => Ok(None),
    }
}

fn comment(bytes: &[u8], pos: usize) -> Result<Option<Trivia>, LexError> {
    match scan_single_line_comment(bytes, pos) {
        Some(t) => Ok(Some(t)),
        None => scan_multi_line_comment(bytes, pos),
    }
}

fn ordinary_trivia(bytes: &[u8], pos: usize) -> Result<Option<Trivia>, LexError> {
    if scan_conflict_marker(bytes, pos).is_some() {
        return Err(LexError::ConflictMarker { offset: pos });
    }
    if let Some(stop) = scan_line_terminator_sequence(bytes, pos) {
        return Ok(Some(piece(TriviaKind::LineTerminator, pos, stop)));
    }
    let stop = space_run(bytes, pos);
    if pos < stop {
        return Ok(Some(piece(TriviaKind::Space, pos, stop)));
    }
    comment(bytes, pos)
}

pub fn scan_trivia(bytes: &[u8], pos: usize) -> Result<Option<Trivia>, LexError> {
    if let Some(item) = scan_source_start(bytes, pos)? {
        return Ok(Some(item));
    }
    ordinary_trivia(bytes, pos)
}

pub fn scan_leading(bytes: &[u8], mut pos: usize) -> Result<(Vec<Trivia>, usize), LexError> {
    let mut items = Vec::new();
    while let Some(t) = scan_trivia(bytes, pos)? {
        pos = t.span.stop;
        items.push(t);
    }
    Ok((items, pos))
}

#[cfg(test)]
mod tests {
    use super::{
        LexError, TriviaKind, scan_leading, scan_multi_line_comment, scan_single_line_comment,
        scan_source_start, scan_trivia,
    };

    fn scanned(bytes: &[u8], start: usize, stop: usize) -> TriviaKind {
        let Ok(Some(trivia)) = scan_trivia(bytes, start) else {
            panic!("expected trivia at {start} in {bytes:?}");
        };
        assert_eq!((trivia.span.start, trivia.span.stop), (start, stop));
        trivia.kind
    }

    fn block(bytes: &[u8], start: usize, stop: usize) -> bool {
        let TriviaKind::BlockComment { has_line_break } = scanned(bytes, start, stop) else {
            panic!("expected block comment in {bytes:?}");
        };
        has_line_break
    }

    #[test]
    fn hashbang_body_excludes_only_line_terminators() {
        for line in ["", "\n", "\r", "\r\n", "\u{2028}", "\u{2029}"] {
            let text = alloc::format!("#!\0\u{85}🦊{line}");
            let Ok(Some(item)) = scan_source_start(text.as_bytes(), 0) else {
                panic!("expected hashbang");
            };
            assert!(matches!(item.kind, TriviaKind::Hashbang));
            assert_eq!((item.span.start, item.span.stop), (0, 9));
        }
        for prefix in [" ", "\u{feff}", "/*🦊*/", "#!\n"] {
            let text = alloc::format!("{prefix}#!");
            assert!(matches!(
                scan_source_start(text.as_bytes(), prefix.len()),
                Err(LexError::MisplacedHashbang { offset }) if offset == prefix.len()
            ));
        }
    }

    #[test]
    fn only_a_complete_initial_bom_starts_a_space_run() {
        let bytes = "\u{feff}\u{feff}\u{85}\t\r".as_bytes();
        let Ok(Some(item)) = scan_source_start(bytes, 0) else {
            panic!("expected initial whitespace");
        };
        assert!(matches!(item.kind, TriviaKind::Space));
        assert_eq!((item.span.start, item.span.stop), (0, 9));
        assert!(matches!(scan_source_start(bytes, 3), Ok(None)));
        for other in [&b""[..], b"#", b" ", b"\xef", b"\xef\xbb", b"\xef\xbb\xbe"] {
            assert!(matches!(scan_source_start(other, 0), Ok(None)));
        }
        assert!(matches!(scan_source_start(bytes, usize::MAX), Ok(None)));
    }

    #[test]
    fn hashbang_line_break_and_spaces_stay_separate_in_leading_trivia() {
        let bytes = "#!//\0\u{85}\r\n\u{feff} x".as_bytes();
        let Ok((items, stop)) = scan_leading(bytes, 0) else {
            panic!("expected hashbang and whitespace");
        };
        assert_eq!(&bytes[stop..], b"x");
        assert_eq!(items.len(), 3);
        assert!(matches!(items[0].kind, TriviaKind::Hashbang));
        assert!(matches!(items[1].kind, TriviaKind::LineTerminator));
        assert!(matches!(items[2].kind, TriviaKind::Space));
        assert_eq!((items[0].span.stop, items[1].span.stop, stop), (7, 9, 13));
        for (src, pos) in [("\u{feff}#!", 3), ("/*🦊*/#!", 8), ("#!x\n#!", 4)] {
            assert!(matches!(
                scan_leading(src.as_bytes(), 0),
                Err(LexError::MisplacedHashbang { offset }) if offset == pos
            ));
        }
    }

    #[test]
    fn leading_reports_the_first_marker_after_comments_and_line_breaks() {
        for marker in ["<<<<<<< a", "||||||| base", "=======\0", ">>>>>>> b"] {
            let text = alloc::format!("/*🍐*/\u{2028}{marker}\n>>>>>>> next\n/*");
            for start in [0, 8, 11] {
                assert!(matches!(
                    scan_leading(text.as_bytes(), start),
                    Err(LexError::ConflictMarker { offset: 11 })
                ));
            }
        }
    }

    #[test]
    fn marker_text_does_not_interrupt_comments_or_start_after_indentation() {
        for text in ["/*\n<<<<<<< a\n*/", "//======= b\n", "#!>>>>>>> c\n"] {
            let Ok((_, stop)) = scan_leading(text.as_bytes(), 0) else {
                panic!("expected trivia");
            };
            assert_eq!(stop, text.len());
        }
        for text in ["\n <<<<<<< a", "\u{85}======= b", "/*x*/>>>>>>> c"] {
            let Ok((_, stop)) = scan_leading(text.as_bytes(), 0) else {
                panic!("expected punctuation");
            };
            assert_eq!(stop, text.len() - 9);
        }
    }

    #[test]
    fn spaces_stop_before_a_line_or_nul() {
        let bytes = b"x\t\x0b\x0c \r\n \0";
        assert!(matches!(scanned(bytes, 1, 5), TriviaKind::Space));
        assert!(matches!(scanned(bytes, 5, 7), TriviaKind::LineTerminator));
        assert!(matches!(scanned(bytes, 7, 8), TriviaKind::Space));
        assert!(matches!(scan_trivia(bytes, 8), Ok(None)));
    }

    #[test]
    fn unicode_and_ascii_spaces_share_one_span_until_a_line_or_invalid_byte() {
        let bytes = "x\u{85} \u{200b}\u{feff}\u{2028}\u{a0}\t".as_bytes();
        assert!(matches!(scanned(bytes, 1, 10), TriviaKind::Space));
        assert!(matches!(scanned(bytes, 10, 13), TriviaKind::LineTerminator));
        assert!(matches!(scanned(bytes, 13, 16), TriviaKind::Space));
        assert!(matches!(scan_trivia(bytes, 2), Ok(None)));
        assert!(matches!(scanned(b" \xe2\x80", 0, 1), TriviaKind::Space));
    }

    #[test]
    fn comment_rules_distinguish_misses_from_missing_closers() {
        let line = b"x//\0\xc2\x85\xe2\x80\xa8";
        assert!(matches!(scan_multi_line_comment(line, 1), Ok(None)));
        let Some(t) = scan_single_line_comment(line, 1) else {
            panic!("expected a line comment");
        };
        assert!(matches!(t.kind, TriviaKind::LineComment));
        assert_eq!((t.span.start, t.span.stop), (1, 6));

        let block = b"x/*\0\xc2\x85\xe2\x80\xa8*/";
        assert!(scan_single_line_comment(block, 1).is_none());
        let Ok(Some(t)) = scan_multi_line_comment(block, 1) else {
            panic!("expected a block comment");
        };
        assert!(matches!(
            t.kind,
            TriviaKind::BlockComment {
                has_line_break: true
            }
        ));
        assert_eq!((t.span.start, t.span.stop), (1, 11));
        assert!(matches!(
            scan_multi_line_comment(&block[..10], 1),
            Err(LexError::UnterminatedComment { offset: 10 })
        ));
    }

    #[test]
    fn line_endings_stop_line_comments_and_flag_block_comments() {
        for ending in ["\n", "\r", "\r\n", "\u{2028}", "\u{2029}"] {
            let line = alloc::format!("x//\0{ending}y");
            let bytes = line.as_bytes();
            assert!(matches!(scanned(bytes, 1, 4), TriviaKind::LineComment));
            assert!(matches!(
                scanned(bytes, 4, 4 + ending.len()),
                TriviaKind::LineTerminator
            ));
            let text = alloc::format!("/*{ending}*/*/");
            assert!(block(text.as_bytes(), 0, 4 + ending.len()));
        }
    }

    #[test]
    fn first_closing_pair_ends_the_block() {
        assert!(!block(b"/**/\n", 0, 4));
        assert!(!block(b"x/***/", 1, 6));
        assert!(!block(b"/*a/*b*/\n*/", 0, 8));
        assert!(block(b"/*a\nb\rc*/\n", 0, 9));
    }

    #[test]
    fn partial_utf8_and_nul_are_comment_bytes() {
        for bytes in [&b"//"[..], b"//\0", b"//\xe2", b"//\xe2\x80"] {
            assert!(matches!(
                scanned(bytes, 0, bytes.len()),
                TriviaKind::LineComment
            ));
        }
        assert!(!block(b"/*\0\xe2\x80*/", 0, 7));
    }

    #[test]
    fn unclosed_blocks_report_eof() {
        for bytes in [&b"x/*"[..], b"x/*/", b"x/**", b"x/*\n\0*"] {
            assert!(matches!(
                scan_trivia(bytes, 1),
                Err(LexError::UnterminatedComment { offset }) if offset == bytes.len()
            ));
        }
    }

    #[test]
    fn non_trivia_and_out_of_bounds_positions_do_not_match() {
        for bytes in [&b""[..], b"/", b"/x/", b"\xe2", b"\xe2\x80", b"\0"] {
            assert!(matches!(scan_trivia(bytes, 0), Ok(None)));
        }
        assert!(matches!(scan_trivia(b"//", 2), Ok(None)));
        assert!(matches!(scan_trivia(b"/*", usize::MAX), Ok(None)));
    }

    #[test]
    fn leading_pieces_keep_their_order_and_stop_at_the_next_token() {
        let bytes = "a \t//b\r\n/*\u{2029}*/ /**/x".as_bytes();
        let Ok((items, stop)) = scan_leading(bytes, 1) else {
            panic!("expected leading trivia");
        };
        assert_eq!(&bytes[stop..], b"x");
        let spans = [(1, 3), (3, 6), (6, 8), (8, 15), (15, 16), (16, 20)];
        assert_eq!(items.len(), spans.len());
        for (item, expected) in items.iter().zip(spans) {
            assert_eq!((item.span.start, item.span.stop), expected);
        }
        assert!(matches!(items[0].kind, TriviaKind::Space));
        assert!(matches!(items[1].kind, TriviaKind::LineComment));
        assert!(matches!(items[2].kind, TriviaKind::LineTerminator));
        assert!(matches!(
            items[3].kind,
            TriviaKind::BlockComment {
                has_line_break: true
            }
        ));
        assert!(matches!(items[4].kind, TriviaKind::Space));
        assert!(matches!(
            items[5].kind,
            TriviaKind::BlockComment {
                has_line_break: false
            }
        ));
    }

    #[test]
    fn no_leading_trivia_preserves_the_start_position() {
        for (bytes, pos) in [(&b""[..], 0), (b"/x/", 0), (b" ", 1), (b"/*", usize::MAX)] {
            assert!(matches!(
                scan_leading(bytes, pos),
                Ok((items, next)) if items.is_empty() && next == pos
            ));
        }
    }

    #[test]
    fn leading_reports_an_unclosed_block_after_complete_pieces() {
        let bytes = b"x /**/\n//c\r\n/*open";
        assert!(matches!(
            scan_leading(bytes, 1),
            Err(LexError::UnterminatedComment { offset }) if offset == bytes.len()
        ));
    }

    #[test]
    fn long_leading_run_reaches_eof() {
        let bytes = alloc::vec![b'\n'; 65_536];
        let Ok((items, stop)) = scan_leading(&bytes, 0) else {
            panic!("expected leading line terminators");
        };
        assert_eq!(stop, bytes.len());
        assert_eq!(items.len(), bytes.len());
        for (i, item) in items.iter().enumerate() {
            assert!(matches!(item.kind, TriviaKind::LineTerminator));
            assert_eq!((item.span.start, item.span.stop), (i, i + 1));
        }
    }
}
