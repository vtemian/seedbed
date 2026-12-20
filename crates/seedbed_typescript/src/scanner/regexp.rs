use super::identifier::is_identifier_part;
use super::match_byte;
use super::utf8::scan_source_character;
use crate::error::LexError;
use crate::text::Span;

pub struct RegexpLiteral {
    pub span: Span,
    pub close: usize,
}

fn raw(bytes: &[u8], origin: usize, pos: usize) -> Result<usize, LexError> {
    let Some(step) = scan_source_character(bytes, pos)? else {
        return Err(LexError::UnterminatedRegex { offset: origin });
    };
    if matches!(step.value, 10 | 13 | 0x2028 | 0x2029) {
        return Err(LexError::UnterminatedRegex { offset: origin });
    }
    Ok(step.next)
}

pub fn scan_regexp_escape(
    bytes: &[u8],
    origin: usize,
    pos: usize,
) -> Result<Option<usize>, LexError> {
    let Some(next) = match_byte(bytes, pos, b'\\') else {
        return Ok(None);
    };
    Ok(Some(raw(bytes, origin, next)?))
}

fn text(bytes: &[u8], origin: usize, pos: usize) -> Result<Option<usize>, LexError> {
    match scan_regexp_escape(bytes, origin, pos)? {
        Some(next) => Ok(Some(next)),
        None => Ok(Some(raw(bytes, origin, pos)?)),
    }
}

fn class_step(bytes: &[u8], origin: usize, pos: usize) -> Result<Option<usize>, LexError> {
    if match_byte(bytes, pos, b']').is_some() {
        return Ok(None);
    }
    text(bytes, origin, pos)
}

pub fn scan_regexp_class(
    bytes: &[u8],
    origin: usize,
    pos: usize,
) -> Result<Option<usize>, LexError> {
    let Some(mut cursor) = match_byte(bytes, pos, b'[') else {
        return Ok(None);
    };
    while let Some(next) = class_step(bytes, origin, cursor)? {
        cursor = next;
    }
    Ok(Some(cursor + 1))
}

fn body_step(bytes: &[u8], origin: usize, pos: usize) -> Result<Option<usize>, LexError> {
    if match_byte(bytes, pos, b'/').is_some() {
        return Ok(None);
    }
    match scan_regexp_class(bytes, origin, pos)? {
        Some(next) => Ok(Some(next)),
        None => text(bytes, origin, pos),
    }
}

pub fn scan_regexp_body(bytes: &[u8], origin: usize, mut pos: usize) -> Result<usize, LexError> {
    while let Some(next) = body_step(bytes, origin, pos)? {
        pos = next;
    }
    Ok(pos)
}

fn flag_step(bytes: &[u8], pos: usize) -> Result<Option<usize>, LexError> {
    let Some(step) = scan_source_character(bytes, pos)? else {
        return Ok(None);
    };
    if is_identifier_part(step.value) {
        return Ok(Some(step.next));
    }
    Ok(None)
}

pub fn scan_regexp_flags(bytes: &[u8], mut pos: usize) -> Result<usize, LexError> {
    while let Some(next) = flag_step(bytes, pos)? {
        pos = next;
    }
    Ok(pos)
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn opening(bytes: &[u8], pos: usize) -> Option<usize> {
    let Some(start) = match_byte(bytes, pos, b'/') else {
        return None;
    };
    if match_byte(bytes, start, b'/').is_some() || match_byte(bytes, start, b'*').is_some() {
        return None;
    }
    Some(start)
}

pub fn scan_regexp_literal(bytes: &[u8], start: usize) -> Result<Option<RegexpLiteral>, LexError> {
    let Some(body) = opening(bytes, start) else {
        return Ok(None);
    };
    let close = scan_regexp_body(bytes, start, body)?;
    let stop = scan_regexp_flags(bytes, close + 1)?;
    Ok(Some(RegexpLiteral {
        span: Span { start, stop },
        close,
    }))
}

#[cfg(test)]
mod tests {
    use super::{
        scan_regexp_body, scan_regexp_class, scan_regexp_escape, scan_regexp_flags,
        scan_regexp_literal,
    };
    use crate::LexError::{InvalidPosition, InvalidUtf8, UnterminatedRegex};

    #[test]
    fn delimiter_and_flags_keep_their_own_boundaries() {
        for (src, close, stop) in [
            ("/=x/g;", 3, 5),
            ("/[/]/", 4, 5),
            (r"/a\/b/g", 5, 7),
            (r"/[\]/]/", 6, 7),
            ("/[[a]/b]/v", 5, 7),
            ("/[[a]--[b]]/v", 11, 13),
            ("/x/𐐀π9_$🍐", 2, 12),
            (r"/x/g\u0069", 2, 4),
            ("/(/gg", 2, 5),
            ("/\0\u{85}🍐/v", 8, 10),
        ] {
            let bytes = src.as_bytes();
            let Ok(Some(r)) = scan_regexp_literal(bytes, 0) else {
                panic!("expected a regex in {src}");
            };
            assert_eq!((r.span.start, r.close, r.span.stop), (0, close, stop));
            assert!(matches!(scan_regexp_body(bytes, 0, 1), Ok(q) if q == close));
            assert!(matches!(scan_regexp_flags(bytes, close + 1), Ok(q) if q == stop));
        }
    }

    #[test]
    fn misses_do_not_consume_comments_or_other_tokens() {
        for src in [&b"//x/"[..], b"/*x*/", b" /x/", b"", b"#"] {
            assert!(matches!(scan_regexp_literal(src, 0), Ok(None)));
        }
        assert!(matches!(scan_regexp_literal(b"/", usize::MAX), Ok(None)));
        assert!(matches!(scan_regexp_class(b"/x/", 0, 1), Ok(None)));
        assert!(matches!(scan_regexp_escape(b"/x/", 0, 1), Ok(None)));
        assert!(matches!(
            scan_regexp_flags(b"", usize::MAX),
            Err(InvalidPosition { offset: usize::MAX })
        ));
    }

    #[test]
    fn escape_and_class_skip_delimiters_but_never_line_breaks() {
        assert!(matches!(
            scan_regexp_class(br"x /[\]/]/", 2, 3),
            Ok(Some(8))
        ));
        assert!(matches!(
            scan_regexp_escape("x /\\🍐/".as_bytes(), 2, 3),
            Ok(Some(8))
        ));
        for src in [
            "x /",
            "x /[/",
            "x /\\",
            "x /a\n/",
            "x /\\\r\n/",
            "x /[\\\u{2028}]/",
            "x /[\u{2029}]/",
        ] {
            assert!(matches!(
                scan_regexp_literal(src.as_bytes(), 2),
                Err(UnterminatedRegex { offset: 2 })
            ));
        }
    }

    #[test]
    fn malformed_scalars_are_reported_where_the_reader_reaches_them() {
        for (src, bad) in [
            (&b"/\x80/"[..], 1),
            (b"/[\\\xed\xa0\x80]/", 3),
            (b"/x/g\xf0", 4),
        ] {
            assert!(matches!(
                scan_regexp_literal(src, 0),
                Err(InvalidUtf8 { offset }) if offset == bad
            ));
        }
    }
}
