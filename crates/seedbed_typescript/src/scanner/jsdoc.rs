use super::identifier::{IdentifierUnit, scan_identifier_part, scan_identifier_start};
use super::trivia::scan_leading;
use super::utf8::scan_source_character;
use super::{FlaggedLexeme, lexeme};
use crate::error::LexError;
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};

#[derive(Clone, Copy)]
enum PathName {
    Outside,
    Literal,
    Escaped,
}

fn unit(state: PathName, bytes: &[u8], pos: usize) -> Result<Option<IdentifierUnit>, LexError> {
    match state {
        PathName::Outside => scan_identifier_start(bytes, pos),
        PathName::Literal | PathName::Escaped => scan_identifier_part(bytes, pos),
    }
}

fn extend(state: PathName, item: &IdentifierUnit) -> PathName {
    if matches!(state, PathName::Escaped) || item.escape.is_some() {
        PathName::Escaped
    } else {
        PathName::Literal
    }
}

fn path_stop(value: u32) -> bool {
    matches!(value, 44 | 125 | 9 | 11 | 12 | 32)
}

fn path_step(
    bytes: &[u8],
    pos: usize,
    state: PathName,
) -> Result<Option<(usize, PathName)>, LexError> {
    if let Some(item) = unit(state, bytes, pos)? {
        return Ok(Some((item.next, extend(state, &item))));
    }
    let Some(step) = scan_source_character(bytes, pos)? else {
        return Ok(None);
    };
    if path_stop(step.value) {
        return Ok(None);
    }
    let next = if matches!(state, PathName::Literal) && step.value == 45 {
        PathName::Literal
    } else {
        PathName::Outside
    };
    Ok(Some((step.next, next)))
}

fn path_run(bytes: &[u8], mut pos: usize, mut state: PathName) -> Result<usize, LexError> {
    while let Some((next, after)) = path_step(bytes, pos, state)? {
        pos = next;
        state = after;
    }
    Ok(pos)
}

fn ordinary(bytes: &[u8], pos: usize, mode: Mode) -> FlaggedLexeme {
    let (_, start) = scan_leading(bytes, pos)?;
    lexeme(bytes, start, Goal::Normal, mode)
}

fn first(bytes: &[u8], pos: usize, mode: Mode) -> FlaggedLexeme {
    let (leading, start) = scan_leading(bytes, pos)?;
    let (kind, stop, flags) = lexeme(bytes, start, Goal::Normal, mode)?;
    let token = Token {
        kind,
        span: Span { start, stop },
        leading,
        goal: Goal::Normal,
        flags,
    };
    if matches!(kind, TokenKind::Star) && token.preceding_line_break() {
        return ordinary(bytes, stop, mode);
    }
    Ok((kind, stop, flags))
}

fn path_end(bytes: &[u8], pos: usize, mode: Mode) -> Result<usize, LexError> {
    let (kind, stop, _) = first(bytes, pos, mode)?;
    if matches!(
        kind,
        TokenKind::Comma | TokenKind::RightBrace | TokenKind::Eof
    ) {
        return Ok(pos);
    }
    path_run(bytes, stop, PathName::Outside)
}

pub(super) fn namepath_lexeme(bytes: &[u8], start: usize, mode: Mode) -> FlaggedLexeme {
    let (kind, stop, flags) = lexeme(bytes, start, Goal::Normal, mode)?;
    if matches!(kind, TokenKind::KwModule) {
        let last = path_end(bytes, stop, mode)?;
        return Ok((TokenKind::JsdocNamepath, last, flags));
    }
    Ok((kind, stop, flags))
}

#[cfg(test)]
mod tests {
    use super::{PathName, path_run};
    use crate::LexError::{
        InvalidPosition, InvalidUtf8, UnexpectedEndOfText, UnterminatedUnicodeEscape,
    };

    #[test]
    fn delimiters_and_eof_stay_outside_the_tail() {
        for delimiter in [b',', b'}', b'\t', 11, 12, b' '] {
            let bytes = [b'/', b'x', delimiter, 0xff];
            assert!(matches!(path_run(&bytes, 1, PathName::Outside), Ok(2)));
            assert!(matches!(path_run(&bytes, 2, PathName::Outside), Ok(2)));
        }
        let text = "/🍐\r\n\u{2028}\u{2029}\u{a0}\0/*x*/);";
        let result = path_run(text.as_bytes(), 1, PathName::Outside);
        assert_eq!(result.ok(), Some(text.len()));
        assert!(matches!(path_run(b"", 0, PathName::Outside), Ok(0)));
    }

    #[test]
    fn escaping_a_name_changes_which_braces_belong_to_it() {
        for (text, stop) in [
            (r"\u{30}", 5),
            (r"\u{61}", 6),
            (r"x\u{30}", 7),
            (r"x-\u{30}z}", 9),
            (r"\u{61}x-\u{30}", 13),
            (r"a\u0062-\u{30}", 13),
            (r"x.\u{30}", 7),
        ] {
            let result = path_run(text.as_bytes(), 0, PathName::Outside);
            assert_eq!(result.ok(), Some(stop), "{text}");
        }
    }

    #[test]
    fn errors_report_the_first_unread_byte() {
        assert!(matches!(
            path_run(br"x\u{30,", 0, PathName::Outside),
            Err(UnterminatedUnicodeEscape { offset: 6 })
        ));
        assert!(matches!(
            path_run(br"\u{61", 0, PathName::Outside),
            Err(UnexpectedEndOfText { offset: 5 })
        ));
        assert!(matches!(
            path_run(b"x\xff", 0, PathName::Outside),
            Err(InvalidUtf8 { offset: 1 })
        ));
        assert!(matches!(
            path_run(b"", 1, PathName::Outside),
            Err(InvalidPosition { offset: 1 })
        ));
    }
}
