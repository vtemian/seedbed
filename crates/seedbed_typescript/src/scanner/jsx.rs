use super::conflict::scan_conflict_marker;
use super::match_byte;
use super::run::match_pair;
use super::space::is_white_space;
use super::string::string_start;
use super::utf8::{ScalarStep, scan_source_character};
use crate::error::LexError;
use crate::source::read_byte;
use crate::text::Span;
use crate::token::TokenKind;

#[must_use]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub fn scan_jsx_delimiter(bytes: &[u8], pos: usize) -> Option<(TokenKind, usize)> {
    if let Some(stop) = match_pair(bytes, pos, b'<', b'/') {
        return Some((TokenKind::LessSlash, stop));
    }
    if let Some(stop) = match_byte(bytes, pos, b'<') {
        return Some((TokenKind::Less, stop));
    }
    let Some(stop) = match_byte(bytes, pos, b'{') else {
        return None;
    };
    Some((TokenKind::LeftBrace, stop))
}

fn attribute_body(
    bytes: &[u8],
    start: usize,
    mut pos: usize,
    quote: u8,
) -> Result<Option<Span>, LexError> {
    while let Some(step) = read_byte(bytes, pos) {
        if step.value == quote {
            return Ok(Some(Span {
                start,
                stop: step.next,
            }));
        }
        pos = step.next;
    }
    Err(LexError::UnterminatedString { offset: pos })
}

pub fn scan_jsx_attribute_string(bytes: &[u8], pos: usize) -> Result<Option<Span>, LexError> {
    let Some((quote, first)) = string_start(bytes, pos) else {
        return Ok(None);
    };
    attribute_body(bytes, pos, first, quote.byte())
}

enum JsxSpace {
    Horizontal,
    Multiline,
    Text,
}

fn add_space(state: JsxSpace, pos: usize, value: u32) -> JsxSpace {
    if matches!(state, JsxSpace::Text) {
        return JsxSpace::Text;
    }
    if matches!(value, 10 | 13 | 0x2028 | 0x2029) {
        return JsxSpace::Multiline;
    }
    if is_white_space(value) || (pos == 0 && value < 0x10000) {
        return state;
    }
    JsxSpace::Text
}

fn text_step(bytes: &[u8], pos: usize) -> Result<Option<ScalarStep>, LexError> {
    let Some(step) = scan_source_character(bytes, pos)? else {
        return Ok(None);
    };
    if step.value == 123 {
        return Ok(None);
    }
    if step.value == 60 {
        if scan_conflict_marker(bytes, pos).is_some() {
            return Err(LexError::ConflictMarker { offset: pos });
        }
        return Ok(None);
    }
    if step.value == 62 {
        return Err(LexError::UnexpectedJsxGreater { offset: pos });
    }
    if step.value == 125 {
        return Err(LexError::UnexpectedJsxRightBrace { offset: pos });
    }
    Ok(Some(step))
}

fn text_run(bytes: &[u8], mut pos: usize) -> Result<(usize, JsxSpace), LexError> {
    let mut state = JsxSpace::Horizontal;
    while let Some(step) = text_step(bytes, pos)? {
        state = add_space(state, pos, step.value);
        pos = step.next;
    }
    Ok((pos, state))
}

pub struct JsxText {
    pub span: Span,
    pub all_white_spaces: bool,
}

pub fn scan_jsx_text(bytes: &[u8], start: usize) -> Result<Option<JsxText>, LexError> {
    if scan_jsx_delimiter(bytes, start).is_some() {
        return Ok(None);
    }
    let (stop, state) = text_run(bytes, start)?;
    if stop == start {
        return Ok(None);
    }
    Ok(Some(JsxText {
        span: Span { start, stop },
        all_white_spaces: matches!(state, JsxSpace::Multiline),
    }))
}

#[cfg(test)]
mod tests {
    use super::{scan_jsx_attribute_string, scan_jsx_delimiter, scan_jsx_text};
    use crate::LexError::{
        ConflictMarker, InvalidPosition, InvalidUtf8, UnexpectedJsxGreater,
        UnexpectedJsxRightBrace, UnterminatedString,
    };
    use crate::TokenKind::{LeftBrace, Less, LessSlash};

    fn text(src: &str, start: usize, raw: &str, all_white_spaces: bool) {
        let Ok(Some(item)) = scan_jsx_text(src.as_bytes(), start) else {
            panic!("expected JSX text at {start} in {src:?}");
        };
        let span = item.span;
        assert_eq!((span.start, span.stop), (start, start + raw.len()));
        assert_eq!(&src[span.start..span.stop], raw);
        assert_eq!(item.all_white_spaces, all_white_spaces, "{src:?}");
    }

    #[test]
    fn child_text_keeps_raw_bytes_up_to_the_next_delimiter() {
        text("<A> // </A>", 3, " // ", false);
        text("<A>/*x*/{x}", 3, "/*x*/", false);
        text("&gt;&#125;{", 0, "&gt;&#125;", false);
        text("\0\\{", 0, "\0\\", false);
        text("<A>🍐\r\nπ</A>", 3, "🍐\r\nπ", false);
        for (src, pos) in [("<A>", 3), ("<A></A>", 3), ("<B/>", 0), ("{x}", 0)] {
            assert!(matches!(scan_jsx_text(src.as_bytes(), pos), Ok(None)));
        }
    }

    #[test]
    fn whitespace_only_children_require_a_line_break() {
        text(" \t ", 0, " \t ", false);
        text(" \r\n <", 0, " \r\n ", true);
        text("\u{85}\u{2028} ", 0, "\u{85}\u{2028} ", true);
        text(
            "<A>\u{feff}\u{200b}\u{2029}",
            3,
            "\u{feff}\u{200b}\u{2029}",
            true,
        );
        text("\nx", 0, "\nx", false);
    }

    #[test]
    fn compiler_whitespace_flag_ignores_only_the_first_utf16_unit_at_byte_zero() {
        text("x\n", 0, "x\n", true);
        text("π\n", 0, "π\n", true);
        text("🍐\n", 0, "🍐\n", false);
        text("<A>x\n", 3, "x\n", false);
    }

    #[test]
    fn child_text_reports_the_first_raw_delimiter_error_in_bytes() {
        assert!(matches!(
            scan_jsx_text("<A>🍐>π}".as_bytes(), 3),
            Err(UnexpectedJsxGreater { offset: 7 })
        ));
        assert!(matches!(
            scan_jsx_text("<A>🍐}>".as_bytes(), 3),
            Err(UnexpectedJsxRightBrace { offset: 7 })
        ));
        let marker = b"\n<<<<<<< HEAD\n";
        assert!(matches!(scan_jsx_text(marker, 1), Ok(None)));
        assert!(matches!(
            scan_jsx_text(marker, 0),
            Err(ConflictMarker { offset: 1 })
        ));
        text("\n=======\n<", 0, "\n=======\n", false);
    }

    #[test]
    fn child_text_rejects_malformed_scalars_and_past_end_positions() {
        assert!(matches!(
            scan_jsx_text(b" \xc2", 0),
            Err(InvalidUtf8 { offset: 1 })
        ));
        assert!(matches!(
            scan_jsx_text(b"\x80<", 0),
            Err(InvalidUtf8 { offset: 0 })
        ));
        for pos in [2, usize::MAX] {
            assert!(matches!(
                scan_jsx_text(b" ", pos),
                Err(InvalidPosition { offset }) if offset == pos
            ));
        }
    }

    #[test]
    fn child_delimiters_prefer_the_closing_tag_even_before_an_asterisk() {
        let bytes = b"<</*x*/{x}";
        assert!(matches!(scan_jsx_delimiter(bytes, 0), Some((Less, 1))));
        assert!(matches!(scan_jsx_delimiter(bytes, 1), Some((LessSlash, 3))));
        assert!(matches!(scan_jsx_delimiter(bytes, 7), Some((LeftBrace, 8))));
        assert!(matches!(scan_jsx_delimiter(b"<", 0), Some((Less, 1))));
        assert!(matches!(scan_jsx_delimiter(b"</", 0), Some((LessSlash, 2))));
        assert!(matches!(scan_jsx_delimiter(b"<=", 0), Some((Less, 1))));
    }

    #[test]
    fn neither_reader_skips_trivia_or_consumes_unrelated_bytes() {
        for src in ["", " {x}", "/*x*/'v'", "//x\n<B", ">", "}", "&lt;"] {
            for pos in [0, src.len(), usize::MAX] {
                assert!(scan_jsx_delimiter(src.as_bytes(), pos).is_none());
                assert!(matches!(
                    scan_jsx_attribute_string(src.as_bytes(), pos),
                    Ok(None)
                ));
            }
        }
        assert!(matches!(scan_jsx_attribute_string(b"{x}", 0), Ok(None)));
    }

    #[test]
    fn attributes_end_at_the_first_matching_quote_even_after_a_backslash() {
        for (src, start, raw) in [
            ("''", 0, "''"),
            ("x=\"a\\\"b\"", 2, "\"a\\\""),
            ("x='a\\'b'", 2, "'a\\'"),
            ("🍐'🍐\r\n&amp;'/>", 4, "'🍐\r\n&amp;'"),
            ("\"\\u{41}\\8\"/>", 0, "\"\\u{41}\\8\""),
            ("x='\"\0{}<>/*x*/'/>", 2, "'\"\0{}<>/*x*/'"),
        ] {
            let Ok(Some(span)) = scan_jsx_attribute_string(src.as_bytes(), start) else {
                panic!("expected attribute string in {src:?}");
            };
            assert_eq!(span.start, start);
            assert_eq!(&src[span.start..span.stop], raw);
        }
    }

    #[test]
    fn unterminated_attributes_report_eof_in_bytes() {
        for src in ["p='", "p='🍐\n", "p=\"x\\", "p=\"x'\r\n/>"] {
            assert!(matches!(
                scan_jsx_attribute_string(src.as_bytes(), 2),
                Err(UnterminatedString { offset }) if offset == src.len()
            ));
        }
    }
}
