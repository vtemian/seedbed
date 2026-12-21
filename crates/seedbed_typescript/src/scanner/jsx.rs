use super::match_byte;
use super::run::match_pair;
use super::string::string_start;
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

#[cfg(test)]
mod tests {
    use super::{scan_jsx_attribute_string, scan_jsx_delimiter};
    use crate::LexError::UnterminatedString;
    use crate::TokenKind::{LeftBrace, Less, LessSlash};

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
